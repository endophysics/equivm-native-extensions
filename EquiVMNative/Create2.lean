import Reasoning.Reach

open Ethereum Ethereum.EVM

namespace Reasoning.Reach

open Reasoning.Theory

/-- Advance zero-endowment `CREATE2` or report out of gas. The child is the stock
creation transition, and the continuation charges the base cost plus the actual net
child gas, regardless of whether creation succeeds. -/
theorem RD.create2Zero {fork : Fork} {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {pc aw : UInt256} {mem rdata : ByteArray} {σ : AccountMap} {k C : Nat}
    {offset size salt : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (⟨0⟩ :: offset :: size :: salt :: t) mem aw rdata σ k C)
    (hdec : decode code pc = some (.CREATE2, .none)) (hperm : ee.perm = true)
    (hdepth : ee.depth.val < 1024)
    (hnonce : ((σ.get? ee.codeOwner).getD default).nonce.toNat < 2^64 - 1)
    (hsize : size.toNat ≤ 49152)
    (hinit : (mem.readWithPadding offset.toNat size.toNat).size ≤ 49152)
    (hov : t.length + 1 ≤ 1024) :
    X fork (g.toNat + 1) (D_J code 0) s0 = .error .OutOfGass ∨
    ∃ (s next : State) (addr : AccountAddress) (post : AccountMap) (left : UInt256)
        (accrued : Substate) (success : Bool) (out : ByteArray),
      let aw' := UInt256.ofNat (MachineState.M aw.toNat offset.toNat size.toNat)
      let mc := Cₘ aw' - Cₘ aw
      let base := GasConstants.Gcreate + GasConstants.Gkeccak256word * ((size.toNat + 31) / 32) + R size.toNat
      let gas := L (((g.subNat C).subNat mc).subNat base).toNat
      let owner := (σ.get? ee.codeOwner).getD default
      X fork (g.toNat + 1) (D_J code 0) s0 = X fork (g.toNat + 1 - k) (D_J code 0) s ∧
      (addr, post, left, accrued, success, out) =
        Lambda (fork := fork) (σ.insert ee.codeOwner {owner with nonce := owner.nonce + ⟨1⟩})
          s0.σ₀ s.substate ee.codeOwner ee.sender (UInt256.ofNat gas) (UInt256.ofNat ee.gasPrice)
          ⟨0⟩ (mem.readWithPadding offset.toNat size.toNat)
          ⟨ee.depth.val + 1, Nat.succ_lt_succ hdepth⟩ (some (Ethereum.UInt256.toByteArray salt))
          ee.header ee.blobVersionedHashes ee.blocks ee.perm ∧
      Xstep fork (D_J code 0) s = .ok (next, .none) ∧ next.substate = accrued ∧
      X fork (g.toNat + 1) (D_J code 0) s0 = X fork (g.toNat + 1 - (k + 1)) (D_J code 0) next ∧
      RD fork code ee g s0 (pc + ⟨1⟩) ((if success then UInt256.ofNat addr.val else ⟨0⟩) :: t)
        mem aw' (if success then .empty else out) post (k + 1)
        (C + (mc + base + (gas - left.toNat))) := by
  rcases h with oog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, _, hacc, hee, hσ₀⟩
  · exact Or.inl oog
  · have decoded : decode s.executionEnv.code s.machineState.pc = some (.CREATE2, .none) := by
      rwa [hcode, hpc]
    have depth : s.executionEnv.depth.val < 1024 := hee ▸ hdepth
    have depthNe : s.executionEnv.depth.val ≠ 1024 := ne_of_lt depth
    have perm : s.executionEnv.perm = true := hee ▸ hperm
    have fits : ¬ (⟨0⟩ :: offset :: size :: salt :: t).length - 4 + 1 > 1024 := by
      simp only [List.length_cons]
      omega
    have sizeBound : ¬ size > ⟨49152⟩ := Nat.not_lt.mpr hsize
    let mc := memoryExpansionCost s .CREATE2
    let base := GasConstants.Gcreate + GasConstants.Gkeccak256word * ((size.toNat + 31) / 32) + R size.toNat
    let gasAfter := (s.machineState.gasAvailable.subNat mc).subNat base
    let gas := L gasAfter.toNat
    let init := s.machineState.memory.readWithPadding offset.toNat size.toNat
    let owner := (s.accountMap.get? s.executionEnv.codeOwner).getD default
    let child := Lambda (fork := fork)
      (s.accountMap.insert s.executionEnv.codeOwner {owner with nonce := owner.nonce + ⟨1⟩})
      s.σ₀ s.substate s.executionEnv.codeOwner s.executionEnv.sender
      (UInt256.ofNat gas) (UInt256.ofNat s.executionEnv.gasPrice) ⟨0⟩ init
      ⟨s.executionEnv.depth.val + 1, Nat.succ_lt_succ depth⟩
      (some (Ethereum.UInt256.toByteArray salt)) s.executionEnv.header
      s.executionEnv.blobVersionedHashes s.executionEnv.blocks true
    let addr := child.1
    let post := child.2.1
    let left := child.2.2.1
    let accrued := child.2.2.2.1
    let success := child.2.2.2.2.1
    let out := child.2.2.2.2.2
    let charge := mc + base + (gas - left.toNat)
    let next : State := { s with
      accountMap := post
      substate := accrued
      machineState := { s.machineState with
        stack := (if success then UInt256.ofNat addr.val else ⟨0⟩) :: t
        pc := s.machineState.pc + ⟨1⟩
        returnData := if success then .empty else out
        gasAvailable := gasAfter.subNat (gas - left.toNat)
        execLength := s.machineState.execLength + 1
        activeWords := UInt256.ofNat (MachineState.M s.machineState.activeWords.toNat offset.toNat size.toNat) } }
    have nonce : ¬ ((s.accountMap.get? s.executionEnv.codeOwner).getD default).nonce.toNat ≥
        2^64 - 1 := by simpa only [hacc, hee] using not_le.mpr hnonce
    have initBound : (s.machineState.memory.readWithPadding offset.toNat size.toNat).size ≤
        49152 := by simpa only [hmem] using hinit
    have balance : (⟨0⟩ : UInt256) ≤ (s.accountMap.get? s.executionEnv.codeOwner).option ⟨0⟩ (·.balance) :=
      Fin.zero_le _
    have balanceNotLt : ¬ (s.accountMap.get? s.executionEnv.codeOwner).option ⟨0⟩ (·.balance) <
        (⟨0⟩ : UInt256) := Fin.not_lt_zero _
    have gasCap : gas ≤ gasAfter.toNat := Nat.sub_le ..
    have refundGuard : ¬ gasAfter.toNat + left.toNat < gas := by omega
    have step : Xstep fork (D_J code 0) s =
        if s.machineState.gasAvailable.toNat < mc + base then .error .OutOfGass else .ok (next, .none) := by
      rw [← hcode, step_create2 s decoded]
      simp only [hstk, fits, perm, not_true_eq_false, if_false, sizeBound]
      rw [collapse_two_stage]
      congr 1
      -- Reduce the checked creation branch without unfolding the child transition.
      simp only [← hstk]
      simp only [nonce, initBound, balance, depth, balanceNotLt, not_lt.mpr initBound,
        and_self, dite_true, if_false]
      simp only [depthNe, or_false]
      change (if gasAfter.toNat + left.toNat < gas then Except.error ExecutionException.OutOfGass
        else Except.ok ({next with machineState.stack :=
          (if success = false then ⟨0⟩ else UInt256.ofNat addr.val) :: t}, none)) = _
      rw [if_neg refundGuard]
      cases hs : success <;> simp [next, hs]
    by_cases enough : C + (mc + base) ≤ g.toNat
    · have hpos : 1 ≤ charge := by
        have : 1 ≤ GasConstants.Gcreate := by decide
        dsimp only [charge, base]
        omega
      have hcap : gas ≤ g.toNat - C - mc - base := by
        simpa only [gasAfter, hgas, Sat256.subNat_toNat] using gasCap
      have hcharge : C + charge ≤ g.toNat := by
        dsimp only [charge]
        omega
      have hnextGas : next.machineState.gasAvailable = g.subNat (C + charge) := by
        change ((s.machineState.gasAvailable.subNat mc).subNat base).subNat (gas - left.toNat) = _
        rw [hgas, Sat256.subNat_sub_add_of_sub_sub, Sat256.subNat_sub_add_of_sub_sub,
          Sat256.subNat_sub_add_of_sub_sub]
        congr 1
        dsimp only [charge]
        omega
      have htrace := hX.trans (stepContinue hgas step hk enough)
      have funded : ¬ s.machineState.gasAvailable.toNat < mc + base := by
        rw [hgas, Sat256.subNat_toNat]
        omega
      have hmc : mc = Cₘ (UInt256.ofNat (MachineState.M aw.toNat offset.toNat size.toNat)) - Cₘ aw := by
        simp [mc, memoryExpansionCost, memoryExpansionCost.μᵢ', hstk, haw]
      refine Or.inr ⟨s, next, addr, post, left, accrued, success, out, hX, ?_,
        by simpa only [if_neg funded] using step, rfl, htrace, ?_⟩
      · simpa only [← hacc, ← hee, ← hmem, ← hσ₀, ← hmc, ← hgas, perm] using (show
          (addr, post, left, accrued, success, out) = child from rfl)
      · change RD fork code ee g s0 _ _ mem _ _ post (k + 1)
          (C + (_ + base + (_ - left.toNat)))
        rw [← hmc, ← hgas]
        have hsteps : k + 1 ≤ C + charge := by omega
        refine RD.startWith (s := next) hcode ?_ rfl hnextGas hsteps hcharge
          htrace hmem ?_ rfl rfl hee hσ₀
        · change s.machineState.pc + _ = _
          rw [hpc]
        · change UInt256.ofNat (MachineState.M s.machineState.activeWords.toNat offset.toNat size.toNat) = _
          rw [haw]
    · exact Or.inl (hX.trans (stepOOG hgas step hk hC (by omega)))

end Reasoning.Reach
