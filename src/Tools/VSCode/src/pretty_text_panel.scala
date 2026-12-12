/*  Title:      Tools/VSCode/src/pretty_text_panel.scala
    Author:     Thomas Lindae, TU Muenchen

Pretty-printed text or HTML with decorations.
*/

package isabelle.vscode


import isabelle._


object Pretty_Text_Panel {
  def apply(
    session: VSCode_Session,
    channel: Channel,
    output: (String, Option[LSP.Decoration]) => JSON.T
  ): Pretty_Text_Panel = new Pretty_Text_Panel(session, channel, output)

  /* The type of an atom, or the sort of a type variable, that printing wraps around it
     (show_markup, as in every interactive session). Browser_Info drops what an element
     wraps, so it is carried to make_ref as an entity of a kind of its own, and becomes the
     title of a span: what jEdit shows on hover. */
  private val typing_kind = "vscode_typing"
  private val typing_title = "vscode_typing_title"

  private def typings(session: VSCode_Session, body: XML.Body): XML.Body =
    body.map {
      case XML.Wrapped_Elem(Markup(name, _), wrapped, body1)
      if name == Markup.TYPING || name == Markup.SORTING =>
        val title =
          ":: " + session.resources.output_text(Pretty.unformatted_string_of(wrapped))
        XML.Elem(
          Markup(Markup.ENTITY, Markup.Kind(typing_kind) ::: List(typing_title -> title)),
          typings(session, body1))
      case XML.Wrapped_Elem(markup, wrapped, body1) =>
        XML.Wrapped_Elem(markup, wrapped, typings(session, body1))
      case XML.Elem(markup, body1) => XML.Elem(markup, typings(session, body1))
      case text => text
    }

  /* The definition of a name, as a link the client's panel script turns into a goto message
     (PIDE/goto_source_file, PIDE/goto_command): the same markup the client makes for a stock
     server's output (pide_html.ts in the extension), and for the same reason as the active
     markup below.

     A definition in a file the server can map -- a library theory, or a theory read from
     disk -- is followed to the file, and any other to the command that made it, which is how
     the prover reports a name defined in a theory being edited: with the id of the command
     and no file at all. The offset is where the name is defined, so the client lands on it
     and not at the start of its line. */
  private def definition_link(
    session: VSCode_Session,
    props: Properties.T,
    body: XML.Body
  ): Option[XML.Elem] = {
    val offset = Position.Def_Offset.unapply(props).getOrElse(0)
    val file_link =
      for {
        file <- Position.Def_File.unapply(props)
        line <- Position.Def_Line.unapply(props)
        if session.store.source_file(file).isDefined
      } yield ("gotoSource", JSON.Object("file" -> file, "line" -> line, "offset" -> offset))
    val command_link =
      for (id <- Position.Def_Id.unapply(props))
      yield ("gotoCommand", JSON.Object("id" -> id, "offset" -> offset))
    (file_link orElse command_link).map({ case (command, arg) =>
      XML.Elem(
        Markup("a", List("data-command" -> command, "data-arg" -> JSON.Format(arg))), body)
    })
  }

  /* Formatted output as HTML, with definitions linked to their source. Shared with the
     infoview, which renders several message lists into one notification.

     Active markup -- a sendback, a dialog's answer -- becomes a span the client's panel
     script turns into PIDE/markup_action with the element: no inline handler, which the
     webview's CSP refuses, and the same markup the client makes for a stock server's
     output (pide_html.ts in the extension). */
  def html(session: VSCode_Session, formatted: XML.Body): String = {
    val node_context =
      new Browser_Info.Node_Context {
        override def make_active(active: XML.Elem, body: XML.Body): Option[XML.Elem] = {
          val arg = Base64.encode(UTF8.bytes(YXML.string_of_tree(active)))
          Some(XML.Elem(
            Markup("span",
              List("class" -> "active", "data-command" -> "markupAction", "data-arg" -> arg)),
            body))
        }

        override def make_ref(props: Properties.T, body: XML.Body): Option[XML.Elem] =
          if (Markup.Kind.get(props) == typing_kind) {
            val title = props.collectFirst({ case (`typing_title`, t) => t }).getOrElse("")
            Some(XML.Elem(Markup("span", List("class" -> "typing", "title" -> title)), body))
          }
          else definition_link(session, props, body)
      }
    val elements =
      Browser_Info.extra_elements.copy(entity = Markup.Elements.full,
        active = Language_Server.active_elements)
    HTML.source(node_context.make_html(elements, typings(session, formatted))).toString
  }
}

class Pretty_Text_Panel private(
  session: VSCode_Session,
  channel: Channel,
  output_json: (String, Option[LSP.Decoration]) => JSON.T
) {
  def resources: VSCode_Resources = session.resources

  private var current_output: List[XML.Elem] = Nil
  private var current_formatted: XML.Body = Nil
  private var margin: Double = resources.message_margin

  private val delay_margin = channel.Delay.last(resources.output_delay) {
    refresh(current_output)
  }

  def update_margin(new_margin: Double): Unit = {
    margin = new_margin
    delay_margin.invoke()
  }

  def refresh(output: List[XML.Elem]): Unit = {
    if (resources.html_output) {
      if (output != current_output) {
        channel.write(output_json(YXML.string_of_body(output), None))
      }
    }
    else {
      val formatted =
        Pretty.formatted(Pretty.separate(output), margin = margin, metric = Symbol.Metric)

      if (formatted != current_formatted) {
        val converted = resources.output_text_xml(formatted)
        val converted_tree = Markup_Tree.from_XML(converted)
        val converted_text = XML.content(converted)

        val document = Line.Document(converted_text)
        val markups =
          converted_tree.cumulate[Option[Markup]](
            Text.Range.full, None, Rendering.text_color_elements,
            { case (_, m) => Some(Some(m.info.markup)) })
        val entries =
          (for {
            case Text.Info(range, Some(markup)) <- markups
            color <- Rendering.get_text_color(markup)
          } yield color -> document.range(range))
            .groupMap(_._1)(p => LSP.Decoration_Range(p._2))
            .iterator.map({ case (c, rs) => LSP.Decoration_Entry.text_color(c, rs) })
            .toList

        channel.write(output_json(converted_text, Some(LSP.Decoration(entries))))
        current_formatted = formatted
      }
    }
    current_output = output
  }
}
