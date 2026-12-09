# Provenance

Residual generic proofs from [Flex verification](https://github.com/flexmeow/flex-contracts/tree/master/verification/equivm), reviewed source snapshot `88d2e615bc833bd130e1fbd9a197edc6411b342d763687f889600f860b17b779` and the subsequent PR54 migration. The original AGPL-3.0 license is retained. The immutable [EquiVM dependency](https://github.com/endophysics/EquiVM/tree/0b08369d6c487d855aad0a6ad73b640d32ac1d0f) owns the promoted memory, storage, terminal, zero-transfer and operational prefix/DELEGATECALL proofs.

| Flex source module | External module |
|---|---|
| `EquiVMTraceSyntax` | `EquiVMNative.TraceSyntax` |
| `EquiVMByteWindows` | `EquiVMNative.ByteWindows` |
| `EquiVMTraceLemmas` | `EquiVMNative.TraceLemmas` |
| `EquiVMStorageFrames` | `EquiVMNative.StorageFrames` |
| `EquiVMStaticCode` | `EquiVMNative.StaticCode` |
| `EquiVMCodeFreeStorage` | `EquiVMNative.CodeFreeStorage` |
| `MessageRollback` | `EquiVMNative.MessageRollback` |
| `EquiVMCreate` | `EquiVMNative.Create` |
| `EquiVMCreate2` | `EquiVMNative.Create2` |
| `EquiVMCreationLemmas` | `EquiVMNative.CreationLemmas` |
| `EquiVMLogObservation` | `EquiVMNative.LogObservation` |
| `EquiVMVyperError` | `EquiVMNative.VyperError` |
| `EquiVMExtensions.NativeCursorFrame` | `EquiVMNative.CursorFrame` |
| `EquiVMOperationalCalls` | `EquiVMNative.OperationalCalls` |
| `NativeChildCall` | `EquiVMNative.ChildReply` |
| `NativeCallOccurrence` | `EquiVMNative.CallOccurrence` |
| `NativeExactState` | `EquiVMNative.ExactState` |
| `NativeForwardedCall` | `EquiVMNative.ForwardedCall` |
| `SelectedCallRegression` | `EquiVMNativeTests.SelectedCallRegression` |

`lake build EquiVMNativeTests` builds the selection, short calldata and inherited-context regression without exporting it from the production library.
