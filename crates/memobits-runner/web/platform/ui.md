# Web UI

Import `ui` from the platform package. The host must grant `ui`. Images and
links additionally require `ui.image` and `ui.link` respectively, and a
host-provided `images` or `links` map from names to same-origin URLs.
The guest supplies only names. The host owns the root and all policy.

## Elements and events

`box`, `button`, `text`, `input`, `checkbox`, `form`, `select`, `option`,
`textarea`, `table`, `row`, `cell`, `list`, `item`, `image` and `link`
create elements with a positive guest-chosen ID and parent ID. Parent zero
selects the root. Options belong to selects, rows to tables, cells to rows,
and items to lists. Containers can hold further elements. IDs are unique
across the broker and at most 1024 handles can be live. `release` removes a
subtree and its listeners. `update` sets text or a control value. Use a text
child to update a container's text without removing its children. `select_value`
selects by option value. `focus` requests focus.

`listen` replaces the element's event mask. Named masks can be added together.
`on_click`, `on_input`, `on_change` and `on_submit` install a single mask.
Events arrive through the host event loop. Use `event_kind`, `event_id`,
`event_x`, and `event_y` to inspect them. `update_event` copies the current
event text into a guest-created text element or control. Keyboard events carry
the key, input and change events carry the control value, and checkbox events
carry the checked state as text. Pointer coordinates are viewport pixels.
Drop events carry the source ID for drags initiated by this UI. Form
submission is prevented so the guest can handle it. No automatic navigation
is performed by form submission.

## Layout and attributes

`flex`, `grid`, `responsive_grid`, `gap`, `padding`, `width_percent` and
`fade` provide common styles. `style` accepts a property number and a
bounded value. The properties in order are display, flex direction,
justification, alignment, grid columns, width, height, padding, margin, gap,
color, background color, font size, border radius, opacity, maximum width,
animation and flex wrapping. Sizes use pixels from 0 to 4096, or negative
percentages from -1 to -100. Grid values 0 to 11 select one to twelve
columns and 12 selects responsive auto-fit. Colors and animation choices
are fixed in ui.mjs. `attribute` supports disabled (0), checked (1),
selected (2), form noValidate (3), accessible label (4),
placeholder (5), submit button (6), draggable (7), grid columns (8),
a text status role (9) and locking a button on click (10). A locked
button disables itself before queuing the click, even in Worker mode.
Use attribute 0 to enable it again after the operation completes.
Text is assigned through DOM text properties. Arbitrary markup, styles,
URLs and scripts are unavailable.

UI text, labels and event values are limited to 16 KiB of UTF-8. Input controls also have a browser character limit.

The DOM lives on the main thread. An isolated Worker needs the host's
message bridge and receives events asynchronously. Browser focus, input,
and drag behavior remain subject to browser rules. Host policies must
restrict image and link targets to appropriate local resources. Browser
navigation from an approved link is a normal user action.

The Chromium checks in ui.cjs exercise creation, controls, layout, events,
policy denial, invalid parents and styles, recursive release and closure.

A component can contain UI children. UI operations only modify handles
created by the UI module. Component headers and lifecycle remain controlled
by the system module. Text events exceeding 16 KiB are rejected with a
limit failure. Use `wire::event_text()` to copy a valid UTF-8 event into an
owned string of up to 4096 bytes. The result reports oversized, binary or
invalid UTF-8 input as an error.
