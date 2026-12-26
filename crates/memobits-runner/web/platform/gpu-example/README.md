# GPU example

Build this directory with the Web platform's build.py and serve the resulting
directory on localhost or HTTPS. The host policy supplies the trusted triangle
and compute shader source. The guest draws the triangle and reads back the
integer 42 from a storage buffer. WebGPU and an available adapter are required.
The same triangle shader also supplies a WebGL2 implementation for host tests.
