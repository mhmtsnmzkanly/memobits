# Typed web facade

Import `web` for typed event kinds, statuses, HTTP methods and formats,
request IDs, endpoint IDs, storage keys and UI and canvas handles.

```text
let req := web::request(10);
req.fetch(web::Method::Get, web::endpoint(1), 2000, web::Format::Text, "");
let canvas := web::canvas(2, 0, 100, 60);
canvas.circle(30, 30, 10, graphics::Blue);
let stamp := web::layer(3, 8, 8);
stamp.fill(0, 0, 8, 8, graphics::Green);
canvas.blit(stamp.borrow(), 64, 16);
canvas.blit(stamp.borrow(), 64, 32);
stamp.release();
canvas.release();
```

Under the `canvas` grant, `Canvas` and `Layer` both support `fill`, `circle`,
`clear` and `blit`. Only a borrowed `Layer` can supply the image for `blit`.
The layer stays off the page and shares the [graphics limits](graphics.md).
Release the layer after its final use. See the [probe](probe/src/main.mb)
for a runnable example using `web` and `graphics`.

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
