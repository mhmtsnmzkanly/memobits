# Local developer alpha rehearsal

This record follows the [A0–A5 criteria](alpha-plan.md). It describes
local evidence for specific operations. The [compatibility contract](../compatibility.md)
and the [beta decision gates](beta.md) remain in effect. No release,
distribution approval, long-term ABI or support guarantee follows from a run.

## A0. Candidate and scope

The [operation map](../../benchmarks/development/alpha/scope.md) names 15
groups of operations, their inventory entries and executable success and
refusal cases. Only those operations on Linux x86-64 GNU and the pinned
local Chromium are in the trial. The candidate includes the
[six code selection and inspection changes](size.md#code-selection-and-publication).

* Reference source `ea9ac84f0faac196e5c706c83bc70c85dd6d2022`.
  The reference executables lack a revision stamp. The default compiler
  matches the [prior numeric record](../../benchmarks/development/numerics/linux.json)
  by SHA-256. Only planning documentation changed between that source
  and the reference. Light was built from the reference tree.
* Candidate `a9ff85ce96d772c5d81694faffbaab3179372f43`, stamped through
  `MEMOBITS_REVISION`. Both pairs report 0.1.0, artifact 2, package 12,
  provider 1. Use the locked release commands in the operation map.
  Default includes Wasmi 2.0.0 and Wasmtime 38.0.4. Light includes Wasmi.
* Rust and Cargo 1.99.0, Linux 6.8.0-163-generic on an AMD Ryzen 9 9950X,
  Python 3.12.3, Node 20.20.2, Playwright 1.66.1 and headless Chromium
  161.0.8219.4 (1260). [Cargo.lock](../../Cargo.lock) at the candidate
  has 309 package entries and SHA-256
  `1ab145196deb1e609c81df704a690826bcd12cf3ba35817cea4dbbad6284f6b3`.
* The [candidate recorder](../../benchmarks/development/alpha/candidate.py)
  matched each archive member to the installed byte hashes. The SDK is
  unchanged across these revisions. The SHA-256 of its sorted path-to-hash
  JSON in both candidate profiles is
  `a915730cd58d7f39f7479b0ba2b4fdcf0e20c41efe05b98735aae085dd5304b3`.

| Local archive | SHA-256 |
| --- | --- |
| Reference default | `e1da8a7921fcfbf8aa9f315692268c1903a19745130a582a3bc42d42cab93a4e` |
| Reference light | `832f2c5e7fb29bc9f4899703c2489f55faf9c58c31ff8b2c854ea2b8513a4b77` |
| Candidate default | `31f56c56199af8e0558230aec03d5e4cef8a7a6487e7eb8e65e8f0223262f436` |
| Candidate light | `c84909246a3e52642bf200f46ecb10aa253e5b0cb3f146034721ccc746de4063` |

Each candidate completed 21 command checks, including 436 guide and 99
portable tests. The [Dispatch Desk check](../../benchmarks/development/dispatch-desk/check.cjs)
verified a dedicated Worker in addition to the service worker. The file
capability witness must use a CLI manifest path. An initial directory
argument stopped at project loading, before any permission check. The
corrected witness requires each specific denial and checks the filesystem.

The project owner retains scope, licensing, maintenance and issue-reporting
decisions. External distribution still needs an approved list, license and
dependency review, designated contacts and a written maintenance policy.
Other operating systems, browser engines, physical devices, remote
services and broader Web or ABI promises remain outside the evidence.
