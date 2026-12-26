# GPU host API

Import `gpu` in a Memobits application. The host grants `gpu.webgl` or
`gpu.webgpu` to create a surface, `gpu.shader` to select a named shader
from the trusted host policy, and `gpu.compute` for storage buffers and
compute pipelines. Shader source is never accepted from a guest command.
The host must review shader source and metadata before including it in
`gpuShaders`. See [the example](gpu-example/README.md).

## Rendering

Create a `Surface` using `webgl` or `webgpu`. WebGL creation is synchronous.
WebGPU emits Ready (40) after adapter and device initialization, or Failed
(41) when unavailable. Create a pipeline using a policy key. WebGPU pipeline
creation also emits Ready or Failed. Handle errors (kind 3) for denied,
invalid, failed or limited synchronous commands. Call `clear` and draw within
the same browser turn for WebGPU canvas presentation. Clear takes an RGBA
packed integer in most-significant-byte order. A value of 255 clears to opaque
black. Depth uses less comparison and blending uses source alpha.

Allocate vertex, Index16, Index32 and uniform buffers using `Surface.buffer`.
Writes use a byte list and require a four-byte aligned offset and length.
A pipeline's vertex layout describes one interleaved float32 buffer. Draw
accepts vertex and index handle IDs, an element count, first element and
instance count. Zero means no buffer. Index data uses little-endian elements.
Textures use RGBA8 and full-size replacement. Samplers support nearest or
linear filtering and clamp to edge. Bind resources by the shader's binding
number. Close a resource when finished. Closing a surface closes its resources.
A pipeline cannot reuse a binding after the original resource was closed,
even if its numeric ID was reused.

Each typed handle exposes an associated `from_id(id)` function for restoring
an existing handle during a later event invocation, for example
`gpu::Surface::from_id(2)` after Ready. Its fields remain private. Restoration
sends no command and creates no host resource; operations still require a live
handle of the expected type and device. Applications must track resource
lifetimes and must not restore a closed or reassigned ID.

## Trusted shader policy

The `gpuShaders` object maps names to objects with optional `webgl` and
`webgpu` entries. A WebGL entry has `vertex` and `fragment` GLSL ES 3.00
source strings. A WebGPU entry has a `code` WGSL string and either
`vertex` and `fragment` entry point names or a `compute` entry point name.
For a vertex buffer, specify `stride` in bytes and `layout` entries
with `location`, `offset` and `components` (one through four float32s).
No layout means the shader can use the vertex index directly.

Optional `bindings` entries contain `binding` and `type`, one of
`uniform`, `storage`, `texture` or `sampler`. WebGPU uses bind group zero
with an automatically inferred layout. WebGL supports uniform blocks,
2D textures and samplers. Its uniform and texture entries also require
the shader's `name`. Set `unit` on texture and sampler entries to the
same texture unit when they are paired. The default unit is the binding
number. Storage and compute require WebGPU.

## Compute and readback

A WebGPU storage buffer is created with `Storage`. Bind it to a compute
pipeline and call `dispatch` with workgroup dimensions. `Buffer.read`
requests a bounded aligned range asynchronously. Readback (60) carries
binary data accessible with `wire::byte` and `wire::len`. The read captures
the buffer at command submission, before subsequent writes in the same turn.
Completion is asynchronous. Failed (41)
indicates an asynchronous error. Browser GPU validation errors can also
arrive after submission. A command's acceptance does not guarantee that
the GPU has completed it.

At most four surfaces, 64 total GPU handles and 64 MiB of tracked surface,
buffer and texture allocations are allowed by default. The publisher can set
`limits.gpuBytes` up to 256 MiB. Surface dimensions are at most
2048 with at most 2,097,152 pixels. Textures are at most 1024 per dimension,
or 2048 with `limits.largeSurfaces`. Allocate an empty texture and upload whole
rows with `texture_rows` for payloads exceeding a single command. Buffers
default to at most 1 MiB. Set `limits.gpuBufferBytes` from 4 bytes to 16 MiB
to change that ceiling. Each upload and readback is at most 1 MiB. Uniform
buffers remain limited to 64 KiB.
Draws are limited to 262,144 elements times instances, dispatches to 4096
workgroups, with at most four GPU submissions and eight asynchronous tasks
pending. Uploads, clears and WebGPU readback copies also count as submissions. Call `Surface.flush`
to receive Flushed (61) after queued work completes, then submit the next
batch. WebGL uses a nonblocking fence and WebGPU uses the queue completion
promise. Browser driver allocations and shader execution costs are not
directly measured. Shader authors must bound work per invocation. Hardware,
browser support and device loss can prevent execution.

## Platform support

| Capability | WebGL2 | WebGPU |
| --- | --- | --- |
| Vertex/index buffers, uniforms | Yes | Yes |
| RGBA8 textures and samplers | Yes | Yes |
| Depth and alpha blending | Yes | Yes |
| Named graphics shaders | GLSL ES 3.00 | WGSL |
| Storage and compute | No | Yes |
| Buffer readback | Yes | Yes |
| Browser Worker guest | Broker runs on main thread | Broker runs on main thread |

The guest sends bounded commands through the existing wire transport. DOM
and GPU objects remain in the browser host. WebGPU requires a secure context
and an available adapter. The host does not expose arbitrary JavaScript,
shader source submission or GPU objects to the guest.
