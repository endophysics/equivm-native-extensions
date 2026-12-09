# EquiVM Native Extensions

Reusable Lean proofs about native EVM execution on top of EquiVM. Use the library for storage frames, creation and log effects, rollback, and selected CALL or DELEGATECALL reasoning. Selected-call proofs bind the actual reached instruction and its successor; a child reply alone does not establish occurrence or parent forwarding.

## Use

Use the pinned Lean toolchain and a compatible [EquiVM revision](lake-manifest.json). With this checkout next to your Lake project, add:

```toml
[[require]]
name = "EquiVMNativeExtensions"
path = "../equivm-native-extensions"
```

Import only the modules you need. For example, a transient write cannot change a different account:

```lean
import EquiVMNative.StorageFrames

open Ethereum Ethereum.EVM Reasoning.Theory

example (m : AccountMap) (owner observer : AccountAddress) (key value : UInt256)
    (distinct : observer ≠ owner) :
    (tstoreAccountMap owner m key value).get? observer = m.get? observer :=
  tstoreAccountMap_get?_ne m observer owner key value distinct
```

From this checkout, run `lake build` for the library and `lake build EquiVMNativeTests` for the separate selected-call regressions.

[AGPL-3.0 license](LICENSE).
