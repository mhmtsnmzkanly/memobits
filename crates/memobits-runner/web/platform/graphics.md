# Graphics and media

Import `graphics` and grant the specific capabilities needed by the app.
Canvas 2D requires `canvas`. Image drawing additionally requires
`canvas.image` and a named same-origin entry in the host's `images` map.
Canvas supports rectangles, lines, circles, fixed-font text, translation,
image drawing and clearing. Coordinates are pixels. Colors are named constants
in graphics.mb. Image drawing completes asynchronously.

`webgl` enables WebGL2. Create a surface with `webgl`, optionally set three
vertices with `vertex`, upload an RGBA byte list with `texture_rgba`, select
the color or grayscale shader with `shader`, and set rotation, scale and
translation with `transform`. Vertex coordinates and translation use
thousandths of clip space, scale uses thousandths and rotation uses degrees.
`draw_mesh` draws the textured quad by default or the supplied triangle.
Textures are limited to 512 by 512. Shader source is fixed by the host.

`webgpu` creates a WebGPU surface asynchronously. After a Ready event,
`paint_gpu` draws a triangle with a selected color, scale and translation.
Scale and translation use thousandths. Browser support and a suitable GPU
adapter are required. All graphics surfaces are limited to 2048 per dimension,
2,097,152 pixels each and 4,194,304 combined. At most eight 2D surfaces,
two WebGL surfaces and two WebGPU surfaces may be live.

`media` permits audio and video from named same-origin entries in the host's
`media` map. Playback may require a user gesture. `camera` and `microphone`
separately permit browser capture through the corresponding helpers. Browser
permission and a secure context are required. Capture is muted locally.
At most two capture handles and four media handles may be live.

Asynchronous operations emit Ready (40) or Failed (41) with the handle ID.
Synchronous denial and validation errors use the broker failure event.
Close each resource with its matching close helper. Closing an ancestor or
session also stops tracks, releases GPU resources and removes media elements.
An in-flight permission prompt cannot be cancelled by the browser. A stream
obtained after closure is stopped immediately. At most eight asynchronous
graphics operations may be pending.

The Chromium checks exercise pixel output for Canvas and WebGL, real WebGPU
rendering into an instrumented offscreen texture, local video and silent audio
playback, fake capture devices, permission denial and cleanup. Headless
SwiftShader does not reliably present WebGPU canvas pixels, so the GPU
readback test redirects the canvas texture to a real offscreen texture.

## Recording and camera frames

The additional `recording` grant permits `record_start` and `record_stop`
on an active capture handle. The browser records WebM using its supported
audio or video codec. A Recorded event (42) contains binary data. Use
`wire::is_binary()` and the wire byte accessors to read it. Recording stops
automatically after ten seconds. Output over 1 MiB is discarded with a failure
event. Releasing the capture stops recording and all tracks, and suppresses
late callbacks. Recording grants no network capability.

`camera_frame` copies a ready camera frame onto a Canvas 2D handle. It requires
the canvas grant and a capture handle created with the camera grant. A frame
that is not ready produces a failure. Browser codec and device availability
remain platform dependent.

Canvas image requests reject redirects, abort on release and accept at most
4 MiB of encoded image data and 4,194,304 decoded pixels.
