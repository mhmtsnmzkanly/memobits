# Hardware diagnostics

This independent Memobits application checks the browser's access to physical
devices and graphics. Build it with the platform [build instructions](../build.md)
using `hardware` as the project directory. Serve the resulting directory on
loopback or HTTPS. Browser permissions and operating system device settings
control access. The app sends no device data to a server.

- Start camera and inspect the preview. Stop camera releases the tracks.
- Start microphone, speak and watch the signal indicator. The meter measures
  the local input level. Stop microphone releases the tracks and audio graph.
- Check WebGL and WebGPU and inspect each rendered shape. Each surface closes
  after five seconds. A missing adapter or unsupported browser can prevent
  rendering.
- Play the local test tone and check the selected output device and volume.
- Show test notification requests permission and displays a browser
  notification. Check the operating system notification area as well as any
  browser permission prompt. The app closes the notification after five seconds.

A successful browser request alone cannot verify a physical camera image,
speaker output, display, or OS notification. Those checks require a person
at the device. Browser autoplay policies may block audio until a user
activation is recognized. Microphone signal can remain low in a quiet room or
with a muted device. The browser may require a page reload after permissions
change. Device prompts cannot be cancelled by the application.

Run the automated browser check with Playwright installed and the built hardware
directory as its argument:

```sh
xvfb-run -a node crates/memobits-runner/web/platform/hardware/test.cjs HARDWARE_DIST
```

The check uses headed Chromium with a temporary persistent profile and fake
camera/microphone devices. Xvfb supplies the display on Linux without a desktop;
on a desktop, the same command can run without `xvfb-run -a`. Notification
permission is granted only for the local test origin. The check verifies that
the native notification request succeeds, not that the OS delivers it.
