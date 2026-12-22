import ThreeGroups
import Echo

/-!
# Necessary and sufficient tests for the layered model

In this file the support is represented by a list. Node names distinguish
the leader, the two witnesses, and the outer nodes. The outer list enumerates
the outer node type without duplicates. A leader target has the form
S.label x = h (leaderValue x) on supported points. Protocol.lean gives the
matching two-round construction in this machine model. The converse uses only the
nonleader observations and therefore holds even without this last condition.
-/

set_option autoImplicit false

namespace ITBFT.Layered

open LayeredEcho ITBFT.Runs

variable {X I A L : Type}

inductive Node (I : Type) where
  | leader
  | witness (i : Bool)
  | outer (j : I)
  deriving DecidableEq

variable (S : Source X I A L)

abbrev Record := {x : X // x ∈ S.support}

def obs (leaderValue : X → A) (x : Record S) : Node I → A
  | .leader => leaderValue x.val
  | .witness i => S.witness i x.val
  | .outer j => S.outer x.val j

def target (x : Record S) : L := S.label x.val

def Legal (ok : Node I → Bool) : Prop :=
  bad (ok .leader) + bad (ok (.witness false)) + bad (ok (.witness true)) ≤ 1 ∧
  bad (ok .leader) + bad (ok (.witness false)) + bad (ok (.witness true))
    + faults (fun j => ok (.outer j)) S.nodes ≤ S.f

def At (leaderValue : X → A) (r : Nat) : Prop :=
  ∃ (U M : Type) (π : Machine (Node I) (Record S) A U M L),
    π.obs = obs S leaderValue ∧ ∀ ok, Legal S ok →
      Agrees π r (fun i => ok i = false) ∧
      (ok .leader = true → Forces π r (target S) (fun i => ok i = false))

/-- Each listed outer identity occurs only once. -/
def Unique : List I → Prop
  | [] => True
  | j :: js => j ∉ js ∧ Unique js

private def total (g : I → Group) (d : Group) (js : List I) : Nat :=
  faults (fun i => decide (g i ≠ d)) js

private theorem totalEq (g h : I → Group) (js : List I)
    (same : ∀ j ∈ js, g j = h j) (d : Group) : total g d js = total h d js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have tail := ih (fun i hi => same i (List.mem_cons.mpr (Or.inr hi)))
    unfold total at tail ⊢
    simp only [faults, same j (by simp), tail]

variable [DecidableEq I]

private def insertGroup (g : I → Group) (j : I) (d : Group) (i : I) :=
  if i = j then d else g i

private theorem totalInsert (g : I → Group) (j : I) (js : List I)
    (fresh : j ∉ js) (d e : Group) :
    total (insertGroup g j d) e (j :: js) = bad (decide (d ≠ e)) + total g e js := by
  have tail : total (insertGroup g j d) e js = total g e js := by
    apply totalEq
    intro i hi
    exact if_neg (fun (he : i = j) => fresh (he ▸ hi))
  change bad (decide (insertGroup g j d j ≠ e)) + total (insertGroup g j d) e js = _
  rw [tail, show insertGroup g j d j = d from if_pos rfl]

private theorem selectLength {ds js : List I} (sel : Select ds js) :
    ds.length ≤ js.length := by
  induction sel with
  | empty => exact Nat.le_refl _
  | drop _ ih => simp only [List.length_cons]; omega
  | keep _ ih => simp only [List.length_cons]; omega

/-- Color all selected outer nodes A. Color b remaining nodes B and c nodes C. -/
private theorem partitionOuter {ds js : List I} (sel : Select ds js)
    (unique : Unique js) (b c : Nat) (size : ds.length + b + c = js.length) :
    ∃ g : I → Group,
      total g .A js = ds.length ∧ total g .B js = b ∧ total g .C js = c ∧
      ∀ i ∈ js, g i = .A → i ∈ ds := by
  induction sel generalizing b c with
  | empty =>
    simp only [List.length_nil] at size
    refine ⟨fun _ => .A, rfl, ?_, ?_, by simp⟩
    · change 0 = b; omega
    · change 0 = c; omega
  | @drop j ds js sel ih =>
    have le := selectLength sel
    obtain ⟨fresh, unique'⟩ := show j ∉ js ∧ Unique js from unique
    simp only [List.length_cons] at size
    let d : Group := if b = 0 then .C else .B
    obtain ⟨g, ha, hb, hc, mem⟩ := ih unique' (b - 1) (if b = 0 then c - 1 else c)
      (by split <;> omega)
    refine ⟨insertGroup g j d, ?_, ?_, ?_, ?_⟩
    · rw [totalInsert g j js fresh, ha]; by_cases h : b = 0 <;> simp [d, h, bad]
    · rw [totalInsert g j js fresh, hb]
      by_cases h : b = 0 <;> simp [d, h, bad] <;> omega
    · rw [totalInsert g j js fresh, hc]
      by_cases h : b = 0 <;> simp [d, h, bad] <;> omega
    · intro i hi
      unfold insertGroup
      split
      · by_cases h : b = 0 <;> simp [d, h]
      · next h => exact mem i ((List.mem_cons.mp hi).resolve_left h)
  | @keep j ds js _ ih =>
    obtain ⟨fresh, unique'⟩ := show j ∉ js ∧ Unique js from unique
    simp only [List.length_cons] at size
    obtain ⟨g, ha, hb, hc, mem⟩ := ih unique' b c (by omega)
    refine ⟨insertGroup g j .A, ?_, ?_, ?_, ?_⟩
    · rw [totalInsert g j js fresh, ha]; simp [bad, Nat.add_comm]
    · rw [totalInsert g j js fresh, hb]; simp [bad]
    · rw [totalInsert g j js fresh, hc]; simp [bad]
    · intro i hi
      unfold insertGroup
      split
      · next h => exact fun _ => List.mem_cons.mpr (Or.inl h)
      · next h => exact fun he => List.mem_cons.mpr (Or.inr (mem i ((List.mem_cons.mp hi).resolve_left h) he))

private def color (i : Bool) (g : I → Group) : Node I → Group
  | .leader => .B
  | .witness w => if w = i then .A else .C
  | .outer j => g j

private def honest (i : Bool) (g : I → Group) (d : Group) (j : Node I) :=
  decide (color i g j ≠ d)

private theorem affordable (i : Bool) (g : I → Group) (d : Group)
    (bound : total g d S.nodes + 1 ≤ S.f) : Legal S (honest i g d) := by
  have cost : bad (honest i g d .leader) + bad (honest i g d (.witness false))
      + bad (honest i g d (.witness true)) = 1 := by
    cases d <;> cases i <;> rfl
  unfold Legal
  rw [cost]
  refine ⟨Nat.le_refl _, ?_⟩
  rw [Nat.add_comm]
  exact bound

/-- The converse quantifies over every number of rounds and all deterministic
machines using the prescribed input map. Group A is the selected witness plus
k−1 outer nodes. Groups B and C each contain f−1 other outer nodes, joined by
the leader and the remaining witness respectively. -/
theorem necessary (leaderValue : X → A) (k : Nat) (hk : 1 ≤ k) (kf : k ≤ S.f)
    (size : S.nodes.length + 3 = 2 * S.f + k)
    (uniq : Unique S.nodes) (allNodes : ∀ j, j ∈ S.nodes)
    (r : Nat) (solve : At S leaderValue r) : WitnessTest S k := by
  obtain ⟨U, M, π, observations, solves⟩ := solve
  intro x hx y hy i sameWitness ds selected len sameOuter
  obtain ⟨g, ha, hb, hc, mem⟩ := partitionOuter selected uniq (S.f - 1) (S.f - 1)
    (by omega)
  have ok (d : Group) : Legal S (honest i g d) := by
    apply affordable
    cases d <;> omega
  have correct (d : Group) :
      Agrees π r (fun j => color i g j = d) ∧
      (Group.B ≠ d → Forces π r (target S) (fun j => color i g j = d)) := by
    have result := solves _ (ok d)
    have eq : (fun j => honest i g d j = false) = (fun j => color i g j = d) := by
      funext j
      simp [honest]
    rw [eq] at result
    exact ⟨result.1, fun h => result.2 (by simp [honest, color, h])⟩
  apply threeGroups π r (target S) (color i g)
    ((correct .C).2 (by decide)) ((correct .A).2 (by decide)) (correct .B).1
    ⟨.witness i, by simp [color]⟩ ⟨.witness (!i), by cases i <;> rfl⟩
    ⟨x,hx⟩ ⟨y,hy⟩
  intro j hj
  rw [observations]
  cases j with
  | leader => cases hj
  | witness w =>
    have h : w = i := by
      by_cases e : w = i
      · exact e
      · simp [color, e] at hj
    subst w
    exact sameWitness
  | outer j => exact sameOuter j (mem j (allNodes j) hj)

#print axioms necessary

end ITBFT.Layered
