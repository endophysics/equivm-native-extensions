import EVM.Semantics
import Std.Data.ExtTreeMap.Lemmas

namespace EquiVMNative

open Ethereum Ethereum.EVM

private def exactAccountEq (a b : Account) : Bool :=
  decide (a.nonce = b.nonce ∧ a.balance = b.balance ∧ a.code = b.code ∧ a.storage = b.storage ∧ a.tstorage = b.tstorage)

local instance : BEq Account where
  beq := exactAccountEq

local instance : LawfulBEq Account where
  rfl := by intro a; exact decide_eq_true (by simp)
  eq_of_beq := by
    intro a b checked
    change exactAccountEq a b = true at checked
    have ⟨nonce, balance, code, storage, transient⟩ := of_decide_eq_true checked
    rcases a with ⟨persistentA, _⟩
    rcases b with ⟨persistentB, _⟩
    cases persistentA
    cases persistentB
    simp_all

/-- Compare one reached account, including absence and transient storage. -/
def nativeAccountEntryCheck (a b : Option Account) : Bool := a == b

theorem native_account_entry_check_sound {a b : Option Account}
    (same : nativeAccountEntryCheck a b = true) : a = b :=
  eq_of_beq same

/-- Exact extensional account-map equality, including transient storage. -/
def nativeAccountMapCheck (a b : AccountMap) : Bool := a == b

theorem native_account_map_check_sound {a b : AccountMap} (same : nativeAccountMapCheck a b = true) : a = b :=
  eq_of_beq same

private def colorEq : Batteries.RBColor → Batteries.RBColor → Bool
  | .red, .red | .black, .black => true
  | _, _ => false

private def exactTreeEq {Entry : Type u} [DecidableEq Entry] : Batteries.RBNode Entry → Batteries.RBNode Entry → Bool
  | .nil, .nil => true
  | .node c l v r, .node c' l' v' r' =>
    colorEq c c' && decide (v = v') && exactTreeEq l l' && exactTreeEq r r'
  | _, _ => false

private theorem exactTreeEq_sound {Entry : Type u} [DecidableEq Entry] {a b : Batteries.RBNode Entry}
    (same : exactTreeEq a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [exactTreeEq]
  | node c l v r il ir =>
    cases b with
    | nil => simp [exactTreeEq] at same
    | node c' l' v' r' =>
      simp only [exactTreeEq, Bool.and_eq_true, decide_eq_true_eq] at same
      obtain ⟨⟨⟨colors, value⟩, left⟩, right⟩ := same
      have color : c = c' := by cases c <;> cases c' <;> simp_all [colorEq]
      rw [color, value, il left, ir right]

local instance : DecidableEq LogEntry := fun a b =>
  if h : a.address = b.address ∧ a.topics = b.topics ∧ a.data = b.data then
    isTrue (by cases a; cases b; simp_all)
  else isFalse (fun eq => h (eq ▸ ⟨rfl, rfl, rfl⟩))

/-- Compare the native substate representation, including logs and the
internal trees. Equal members in differently shaped trees need not pass. -/
def nativeSubstateCheck (a b : Substate) : Bool :=
  exactTreeEq a.selfDestructSet.1 b.selfDestructSet.1 &&
  exactTreeEq a.touchedAccounts.1 b.touchedAccounts.1 &&
  decide (a.refundBalance = b.refundBalance) &&
  exactTreeEq a.accessedAccounts.1 b.accessedAccounts.1 &&
  exactTreeEq a.accessedStorageKeys.1 b.accessedStorageKeys.1 &&
  decide (a.logSeries = b.logSeries) &&
  exactTreeEq a.createdAccounts.1 b.createdAccounts.1

theorem native_substate_check_sound {a b : Substate} (same : nativeSubstateCheck a b = true) : a = b := by
  simp only [nativeSubstateCheck, Bool.and_eq_true, decide_eq_true_eq] at same
  obtain ⟨⟨⟨⟨⟨⟨destruct, touched⟩, refund⟩, accessed⟩, storage⟩, logs⟩, created⟩ := same
  have destructEq := Subtype.ext (exactTreeEq_sound destruct)
  have touchedEq := Subtype.ext (exactTreeEq_sound touched)
  have accessedEq := Subtype.ext (exactTreeEq_sound accessed)
  have storageEq := Subtype.ext (exactTreeEq_sound storage)
  have createdEq := Subtype.ext (exactTreeEq_sound created)
  cases a
  cases b
  simp_all

end EquiVMNative
