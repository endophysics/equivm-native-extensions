import Reasoning.Reach

namespace Reasoning.Reach

/-- The native constant-push rule, specialized to a three-byte immediate. -/
theorem RD.push3 {code : ByteArray} {env : Ethereum.ExecutionEnv}
    {gas : Ethereum.Sat256} {start : Ethereum.State} {pc : Ethereum.UInt256}
    {stk : List Ethereum.UInt256} {mem rdata : ByteArray} {aw : Ethereum.UInt256}
    {accounts : Ethereum.AccountMap} {steps cost : Nat}
    (h : RD fork code env gas start pc stk mem aw rdata accounts steps cost) (word : Ethereum.UInt256)
    (decoded : Ethereum.EVM.decode code pc = some (.Push .PUSH3, some (word, 3)))
    (fits : stk.length + 1 ≤ 1024) :
    RD fork code env gas start (pc + Ethereum.UInt256.ofNat 4) (word :: stk) mem aw rdata accounts
      (steps + 1) (cost + 3) :=
  h.pushConst (width := 3) (op := .PUSH3) word (by decide) decoded fits

/-- `evm_run` for symbolic or patched code: choose how to prove opcode and
jump-destination certificates. `raw` steps retain their explicit arguments.
Sequential binders avoid elaborating a deeply nested application chain. -/
syntax "evm_run " term:max " decoding " "(" tacticSeq ")" " jumps " "(" tacticSeq ")"
  " with " "[" evmStep,* "]" : term
syntax "evm_run " term:max " decoding " "(" tacticSeq ")" " with " "[" evmStep,* "]" : term

open Lean in
macro_rules
  | `(evm_run $base:term decoding ($decode:tacticSeq) with [$steps,*]) =>
      `(evm_run $base decoding ($decode) jumps (native_decide) with [$steps,*])
  | `(evm_run $base:term decoding ($decode:tacticSeq) jumps ($valid:tacticSeq) with [$steps,*]) => do
      let cursor := mkIdent (← MonadQuotation.addMacroScope `evm_trace_step)
      let mut body : TSyntax `term := cursor
      for s in steps.getElems.reverse do
        let next ← match s with
          | `(evmStep| raw $op:ident $args*) => `(($cursor).$op $args*)
          | `(evmStep| jump) => `(($cursor).jump (by $decode) (by $valid) (by evm_ov))
          | `(evmStep| jumpiT $cond) => `(($cursor).jumpiT (by $decode) $cond (by $valid) (by evm_ov))
          | `(evmStep| jumpiNT $cond) => `(($cursor).jumpiNT (by $decode) $cond (by evm_ov))
          | `(evmStep| mloadWord $loaded) => `(($cursor).mloadWord (by $decode) $loaded (by evm_ov))
          | `(evmStep| $op:ident $args*) => `(($cursor).$op $args* (by $decode) (by evm_ov))
          | _ => Macro.throwUnsupported
        body ← `(let $cursor := $next; $body)
      `(let $cursor := $base; $body)

end Reasoning.Reach
