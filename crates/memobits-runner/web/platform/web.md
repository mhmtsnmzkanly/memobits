# Typed web facade

Import `web` for typed event kinds, statuses, HTTP methods and formats,
request IDs, endpoint IDs, storage keys and UI and canvas handles.

```text
let req := web::request(10);
req.fetch(web::Method::Get, web::endpoint(1), 2000, web::Format::Text, "");
let canvas := web::canvas(2, 0, 100, 60);
canvas.circle(30, 30, 10, graphics::Blue);
canvas.release();
```

A request's `load`, `save`, `save_event` and `remove` methods take a
Key. A fetch takes an Endpoint. The host checks IDs against its policy.
Elements and canvases have distinct types. Queries and drawing borrow
handles, and release consumes the local handle. IDs remain guest-chosen
and host-side validation still applies to aliases and parent lifetime.
The raw modules remain available for lower-level operations. Event kinds
outside the facade's named subset map to Other and can be inspected with
`wire::kind()`. Use the dedicated [services](services.md), [graphics](graphics.md)
and [gpu](gpu.md) modules for streams, recording and shader operations.
Match each module's event kind and operation ID before reading bytes.
