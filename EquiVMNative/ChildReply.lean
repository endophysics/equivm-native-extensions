import EVM.Semantics
import Reasoning.WordArithmetic

namespace EquiVMNative

open Ethereum Ethereum.EVM Reasoning.Theory

/-- The native reply fields of a zero-value child call. The carrier alone
does not attest that any parent execution reached that call. -/
structure NativeChildReply where
  inputSubstate : Substate
  gas : UInt256
  accounts : AccountMap
  gasLeft : UInt256
  substate : Substate
  output : ByteArray

/-- The stock `Θ` equation for a zero-value `CALL`. The sender is the
parent's storage owner, including when its code runs behind a proxy. -/
def nativeZeroValueCallReply (accounts original : AccountMap) (env : ExecutionEnv)
    (targetWord : UInt256) (payload : ByteArray) (call : NativeChildReply) (success : Bool) : Prop :=
  let target := AccountAddress.ofUInt256 targetWord
  (call.accounts, call.gasLeft, call.substate, success, call.output) =
    Θ .cancun accounts original call.inputSubstate
      env.codeOwner env.sender
      target (toExecute .cancun accounts target) call.gas (UInt256.ofNat env.gasPrice)
      ⟨0⟩ ⟨0⟩ payload (env.depth + 1) env.header env.blobVersionedHashes env.blocks env.perm

/-- The actual EVM word/address conversions in a zero-value `CALL` preserve
the sending account address. -/
theorem native_child_sender (owner : AccountAddress) :
    AccountAddress.ofUInt256 (UInt256.ofNat owner) = owner := by
  rw [accountAddress_ofUInt256_eq_ofNat_toNat,
    UInt256.toNat_ofNat_of_lt (owner.isLt.trans (by decide : 2 ^ 160 < UInt256.size)),
    accountAddress_ofNat_val]

end EquiVMNative
