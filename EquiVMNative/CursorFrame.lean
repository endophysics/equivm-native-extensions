import Reasoning.OperationalPrefix

namespace EquiVMNative

open Ethereum Ethereum.EVM Reasoning.OperationalPrefix

/-- Keep the named projections visible to the next small stepping proof
without unfolding earlier gas, memory-size and substate updates. -/
abbrev cursorFrame (s : State) (env : ExecutionEnv) (accounts : AccountMap)
    (memory : ByteArray) (pc : UInt256) (stack : List UInt256) : State :=
  { s with
    executionEnv := env
    accountMap := accounts
    machineState.memory := memory
    machineState.pc := pc
    machineState.stack := stack }

theorem cursor_frame_eq {s : State} {env accounts memory pc stack}
    (atEnv : s.executionEnv = env) (atMap : s.accountMap = accounts)
    (atMem : s.machineState.memory = memory) (atPC : s.machineState.pc = pc)
    (atStack : s.machineState.stack = stack) : cursorFrame s env accounts memory pc stack = s := by
  cases s
  rename_i machine
  cases machine
  simp_all [cursorFrame]

theorem cursorAt_reframe {fork validJumps n fuel s out env accounts memory pc stack}
    (run : cursorAt fork validJumps n fuel s = some out)
    (same : cursorFrame s env accounts memory pc stack = s) :
    ∃ middle, cursorAt fork validJumps n fuel (cursorFrame middle env accounts memory pc stack) = some out :=
  ⟨s, by rw [same]; exact run⟩

end EquiVMNative
