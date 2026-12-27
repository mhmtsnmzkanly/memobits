# Graphics and media

For programmable shaders and compute see the separate [GPU module](gpu.md).

Import `graphics` and grant the specific capabilities needed by the app.
Canvas 2D requires `canvas`. Image drawing additionally requires
`canvas.image` and a named same-origin entry in the host's `images` map.
Canvas supports rectangles, lines, circles, fixed-font text, translation,
image drawing and clearing. Coordinates are pixels. Colors are named constants
in graphics.mb. Image drawing completes asynchronously.

With the same `canvas` grant, cache a drawing on a detached 2D surface.
The [integration probe](probe/src/main.mb) draws once and stamps twice onto
the visible canvas with ID 7.

```mb
graphics::layer(20, 8, 8);
graphics::fill(20, 0, 0, 8, 8, graphics::Green);
graphics::blit(7, 20, 64, 16);
graphics::blit(7, 20, 64, 32);
graphics::close_canvas(20);
```

`layer(id, width, height)` has no DOM parent and lives until explicitly
closed or the session ends. It uses a normal handle and shares all canvas
count, dimension and pixel limits below. Existing drawing and clear calls
accept its ID. Named images still need `canvas.image` and a Ready event
before stamping.

`blit(target, source, x, y)` draws the entire current layer at native size
onto a different 2D surface, including another layer. The destination
translation applies. Coordinates range from −8192 through 8192, with normal
canvas clipping. Visible canvases, closed handles and non-layer resources
are invalid sources. Later edits or closure leave previously drawn copies
intact. Neither operation exposes pixels to the guest.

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

The basic [graphics tests](graphics.cjs) exercise pixel output for Canvas and WebGL, real WebGPU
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

## Streaming recording

Grant `recording`, `recording.stream` and the relevant capture capabilities. After a capture Ready
event, call `record_stream_start`. Event `RecordingChunk` (43) contains
binary bytes, at most 65,536 per event. Its status is a sequence number starting
at one. Consume or persist the bytes before calling
`record_stream_ack(id, sequence)`. Only one chunk is outstanding. The host
pauses the recorder while awaiting acknowledgement and resumes after draining
queued data. Pausing can introduce gaps in the recording. The host limits
queued data to 1 MiB and stops after one hour. Overflow or encoder failure
produces Failed (41). Browser timeslices are advisory, so an oversized
browser-produced blob can fail the recording.

Call `record_stream_stop` to stop capture encoding. Continue acknowledging
chunks until `RecordingEnded` (44) arrives. Its status is the last sequence
number. Use `append_stream_event` to forward a binary event directly into playback or
use the storage event helper to persist it. Concatenate the chunks in order
to obtain the WebM recording. Close
the capture with `close_media` when finished to stop its tracks. Closing
early discards pending chunks and suppresses callbacks. The existing short
`record_start` and `record_stop` interface remains available.

## Streaming playback

Grant `media`. Call `open_stream` with `StreamAudio` or `StreamVideo`.
Ready (40) means a MediaSource and SourceBuffer are open. Audio accepts WebM
Opus and video accepts WebM VP8/Opus, subject to browser support. Call
`append_stream` with each binary segment in order, up to 65,536 bytes.
Wait for `StreamAppended` (45) before the next append. A busy buffer or more
than 30 seconds of buffered media ahead of playback is rejected with status
4. Retry after playback advances. Old data more than ten seconds behind
playback is removed during append. Call `play` to start playback and
`finish_stream` after the last append completes. Close with `close_media`
to release the element and object URL. Invalid or unsupported segments can
fail asynchronously. Playback may require a user gesture.

## Microphone signal

After a microphone capture becomes Ready, `microphone_meter` samples a
local Web Audio analyser without connecting it to the speakers.
`MicrophoneLevel` (47) carries a level from 0 to 100 in `wire::x()` every
500 ms. This is a scaled RMS indicator, not a calibrated sound measurement.
Call `stop_microphone_meter` or close the capture to release the audio graph.

The browser APIs and their asynchronous behavior are described in the
[MediaStream Recording specification](https://www.w3.org/TR/mediastream-recording/)
and [Media Source Extensions recommendation](https://www.w3.org/TR/2016/REC-media-source-20161117/).
Browser device permissions, supported codecs, secure contexts and available
adapters remain platform dependent. The [hardware diagnostic app](hardware/README.md)
provides manual checks for physical devices and graphics.

The standalone Chromium suite `node media.cjs [PLATFORM_DIST]` exercises
fake-device audio and combined camera/microphone capture, including recording
for more than ten seconds, chunk acknowledgement, audio and video MediaSource
playback, denial and resource cleanup. The hardware app's
`node hardware/test.cjs HARDWARE_DIST` suite checks its built application.
Physical device quality still requires the manual checks in its README.

Capture consumers become available after preview playback succeeds. Failed or
released captures stop their tracks and cannot start recording or metering.
