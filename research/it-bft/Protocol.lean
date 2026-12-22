import Layered

/-!
# An explicit two-round synchronous machine for layered IT-BFT

For a leader target h, the only information sent by the leader is h applied
to its own observation. Identity-tagged alphabets and a distinguished erasure
can be represented in A. A normalized echo or direct label has type L.
A fixed filler is used for each unused field. Since Reach includes self-sends,
a witness uses its own direct label in its own echo slot.

The reduction below derives the delivery premises of Echo.lean from two
successive packet matrices. No premise assumes that a faulty node sends a
consistent packet, or that any two honest nodes receive the same vector.
-/

set_option autoImplicit false
namespace ITBFT.Layered
open LayeredEcho ITBFT.Runs

variable {X I A L : Type} [DecidableEq A] [DecidableEq L]
variable (S : Source X I A L) (leaderValue : X → A) (h : A → L) (erased : A)

abbrev Inbox (I A L : Type) := Node I → L × A
abbrev Memory (I A L : Type) := A × Inbox I A L × Inbox I A L

/-- Interpret a disagreement using the witness whose echo matches the direct
report, preferring witness 2 (false) if neither matches. -/
def readEcho (first second : Inbox I A L) : L :=
  if (second (.witness false)).1 = (second (.witness true)).1 then
    (second (.witness false)).1
  else
    let i := if (second (.witness true)).1 = (first .leader).1 then true else false
    search S i (first (.witness i)).2 (fun j => (first (.outer j)).2) S.support

def protocol :
    Machine (Node I) (Record S) A (Memory I A L) (L × A) L where
  obs := obs S leaderValue
  start := fun _ a => (a, fun _ => (S.defaultLabel, erased), fun _ => (S.defaultLabel, erased))
  send := fun t i _ s =>
    match t, i with
    | 0, .leader => (h s.1, erased)
    | 0, _ => (S.defaultLabel, s.1)
    | 1, .witness _ => ((s.2.1 .leader).1, erased)
    | _, _ => (S.defaultLabel, erased)
  update := fun t _ s inbox =>
    if t = 0 then (s.1, inbox, s.2.2) else (s.1, s.2.1, inbox)
  output := fun i s =>
    match i with
    | .leader => h s.1
    | _ => readEcho S s.2.1 s.2.2

/-- All legal executions admit one common honest decision. If the leader is
honest that decision is prescribed. We use the decision rule on hypothetical
inboxes of every recipient, and require outputs only at honest recipients. -/
theorem protocolCorrect
    (label : ∀ x ∈ S.support, S.label x = h (leaderValue x))
    (k : Nat) (hk : 1 ≤ k) (size : S.nodes.length + 3 = 2*S.f+k)
    (test : WitnessTest S k) (ok : Node I → Bool) (legal : Legal S ok)
    (x : Record S) (s : Node I → Memory I A L)
    (run : Reach (protocol S leaderValue h erased) (fun i => ok i = false) x 2 s) :
    ∃ d, (ok .leader = true → d = target S x) ∧ ∀ i, ok i = true →
      (protocol S leaderValue h erased).output i (s i) = d := by
  cases run with
  | step prev second roundTwo =>
    cases prev with
    | step init first roundOne =>
      cases init with
      | zero =>
        have lead (hl : ok .leader = true) (p : Node I) :
            (first .leader p).1 = S.label x.val := by
          rw [roundOne .leader p (by simp [hl]), label x.val x.property]
          rfl
        let receipts : Run S (Node I) := {
          x := x.val
          supported := x.property
          leaderOK := ok .leader
          witnessOK := fun i => ok (.witness i)
          outerOK := fun j => ok (.outer j)
          localBound := legal.1
          totalBound := legal.2
          direct := fun p => (first .leader p).1
          heard := fun i => (first .leader (.witness i)).1
          witnessReport := fun p i => (first (.witness i) p).2
          outerReport := fun p j => (first (.outer j) p).2
          echo := fun p i => (second (.witness i) p).1
          leaderSends := lead
          leaderToWitness := fun hl i _ => lead hl (.witness i)
          witnessSends := by
            intro p i hi
            dsimp only at hi ⊢
            rw [roundOne (.witness i) p (by simp [hi])]
            rfl
          outerSends := by
            intro p j hj
            dsimp only at hj ⊢
            rw [roundOne (.outer j) p (by simp [hj])]
            rfl
          relays := by
            intro p i hi
            dsimp only at hi ⊢
            rw [roundTwo (.witness i) p (by simp [hi])]
            rfl
        }
        obtain ⟨d, valid, same⟩ := layeredAchievability receipts k hk size test
        refine ⟨d, valid, ?_⟩
        intro j hj
        cases j with
        | leader =>
          change h (leaderValue x.val) = d
          exact (label x.val x.property).symm.trans (valid hj).symm
        | witness i => exact same (.witness i)
        | outer i => exact same (.outer i)

theorem sufficient
    (label : ∀ x ∈ S.support, S.label x = h (leaderValue x))
    (k : Nat) (hk : 1 ≤ k) (size : S.nodes.length + 3 = 2*S.f+k)
    (test : WitnessTest S k) (dummy : A) :
    At S leaderValue 2 := by
  refine ⟨Memory I A L, L × A, protocol S leaderValue h dummy, rfl, ?_⟩
  intro ok legal
  have delivered := protocolCorrect S leaderValue h dummy label k hk size test ok legal
  constructor
  · intro x s run i j hi hj
    obtain ⟨d, _, same⟩ := delivered x s run
    exact (same i (by simpa using hi)).trans (same j (by simpa using hj)).symm
  · intro hl x s run i hi
    obtain ⟨d, valid, same⟩ := delivered x s run
    exact (same i (by simpa using hi)).trans (valid hl)

/-- Theorem 1 at the level of feasible functions. The existence of a protocol
at any finite deadline is equivalent to the witness test, and the same
test suffices with a deadline of two rounds. The list hypothesis represents
the finite set of outer nodes exactly once. -/
theorem layeredFeasibility [DecidableEq I]
    (label : ∀ x ∈ S.support, S.label x = h (leaderValue x))
    (k : Nat) (hk : 1 ≤ k) (kf : k ≤ S.f)
    (size : S.nodes.length + 3 = 2*S.f+k)
    (uniq : Unique S.nodes) (allNodes : ∀ j, j ∈ S.nodes) (dummy : A) :
    ((∃ r, At S leaderValue r) ↔ WitnessTest S k) ∧
    (WitnessTest S k ↔ At S leaderValue 2) := by
  have upper := necessary S leaderValue k hk kf size uniq allNodes
  have lower := fun test => sufficient S leaderValue h label k hk size test dummy
  exact ⟨⟨fun ⟨r, sol⟩ => upper r sol, fun t => ⟨2, lower t⟩⟩,
    ⟨lower, upper 2⟩⟩

#print axioms layeredFeasibility
#print axioms protocolCorrect
#print axioms sufficient
end ITBFT.Layered
