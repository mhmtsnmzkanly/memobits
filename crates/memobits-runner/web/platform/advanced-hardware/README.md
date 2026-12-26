# Advanced device diagnostics

Build locally with the Web SDK prerequisites described in [the platform guide](../README.md).

```sh
web=crates/memobits-runner/web/platform
python3 "$web/build.py" "$web/advanced-hardware" target/advanced-hardware
python3 -m http.server --bind 127.0.0.1 --directory target/advanced-hardware 8001
```

Open http://127.0.0.1:8001/ in a desktop Chromium profile. The example
serial and USB filters deliberately select an unused vendor ID. Before a
physical test, edit the policy to match your own device's documented
vendor ID, interface, IN endpoint and baud rate. Bluetooth uses the standard
battery service and characteristic. Only use equipment you own and have
permission to access. The browser chooser requires a user gesture.

| Test | Expected result |
| --- | --- |
| Location | Grant permission and check the coordinates. Deny permission and check the failure message. |
| Gamepad | Connect and press a button on the gamepad first. Without a connected pad the request fails. |
| Serial / USB / Bluetooth | Select a matching device, then use its read button. Close the device afterward. Reads return hexadecimal bytes. |
| Screen | Select a screen or window. The canvas shows a snapshot. Stop screen sharing afterward. Cancel the chooser to check denial. |

The browser may lack a device API or reject activation after a permission
prompt. The SDK reports failure in these cases. This guest does not write to
devices. Automated Chromium checks use simulated permissions and devices and
cannot establish physical compatibility.
