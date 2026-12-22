import Std

/-!
# Two-round layered decoding (Section III)

A support point contains the whole true record. Each view below is the view of
an honest nonleader. There is no bound on the number of possible views or on
how faulty senders correlate their reports. Symbols and messages are already
normalized, so alphabets may contain erasures and a default.

We prove equivalence of the witness and outer-distance tests, count errors,
prove correctness of a finite search, and resolve the agreement and validity
cases including a faulty leader. The reduction of a synchronous network
execution to these delivery conditions and the entropy statement are separate.
-/

namespace LayeredEcho

variable {X I A L P : Type}

/-- Hamming distance on a list of outer positions. In the paper the list
enumerates the outer nodes without duplicates. -/
def dist [DecidableEq A] (u v : I → A) : List I → Nat
  | [] => 0
  | j :: js => (if u j = v j then 0 else 1) + dist u v js

def bad (honest : Bool) : Nat := if honest then 0 else 1

def faults (ok : I → Bool) : List I → Nat
  | [] => 0
  | j :: js => bad (ok j) + faults ok js

theorem discrepancy [DecidableEq A] (u v : I → A) (ok : I → Bool)
    (delivery : ∀ j, ok j = true → u j = v j) (js : List I) :
    dist u v js ≤ faults ok js := by
  induction js with
  | nil => exact Nat.le_refl 0
  | cons j js ih =>
    simp only [dist, faults]
    apply Nat.add_le_add _ ih
    cases h : ok j with
    | true => simp [delivery j h, bad]
    | false => simp [bad]; split <;> omega

/-- Two records close to the same report vector are close to one another. -/
theorem two_discrepancies [DecidableEq A] (u v r : I → A) (js : List I) :
    dist u v js ≤ dist u r js + dist v r js := by
  induction js with
  | nil => exact Nat.le_refl 0
  | cons j js ih =>
    simp only [dist]
    by_cases h : u j = v j
    · simp only [if_pos h]; omega
    · have t : u j = r j → v j ≠ r j := fun a b => h (a.trans b.symm)
      by_cases a : u j = r j
      · simp only [if_neg h, if_pos a, if_neg (t a)]; omega
      · simp only [if_neg h, if_neg a]; omega

/-- The witness index false denotes node 2 and true denotes node 3.
A common alphabet A can encode disjoint tagged alphabets at different nodes. -/
structure Source (X I A L : Type) where
  support : List X
  nodes : List I
  f : Nat
  positive : 0 < f
  witness : Bool → X → A
  outer : X → I → A
  label : X → L
  defaultLabel : L

variable (S : Source X I A L)

def Separated [DecidableEq A] : Prop :=
  ∀ x ∈ S.support, ∀ y ∈ S.support, ∀ i : Bool,
    S.label x ≠ S.label y → S.witness i x = S.witness i y →
    2 * S.f - 1 ≤ dist (S.outer x) (S.outer y) S.nodes

/-- Select positions in order, each at most once. For a duplicate-free list
of outer nodes this is a canonical list representation of a subset. -/
inductive Select : List I → List I → Prop where
  | empty : Select [] []
  | drop {j : I} {ds js : List I} : Select ds js → Select ds (j :: js)
  | keep {j : I} {ds js : List I} : Select ds js → Select (j :: ds) (j :: js)

theorem extract [DecidableEq A] (u v : I → A) (js : List I) (n : Nat)
    (enough : n + dist u v js ≤ js.length) :
    ∃ ds, Select ds js ∧ ds.length = n ∧ ∀ j ∈ ds, u j = v j := by
  induction js generalizing n with
  | nil =>
    simp [dist] at enough
    exact ⟨[], .empty, by simp [enough], by simp⟩
  | cons j js ih =>
    simp only [dist, List.length_cons] at enough
    by_cases small : n + dist u v js ≤ js.length
    · obtain ⟨ds, sub, len, agree⟩ := ih n small
      exact ⟨ds, .drop sub, len, agree⟩
    · have e : u j = v j := by
        by_cases h : u j = v j
        · exact h
        · simp only [if_neg h] at enough; omega
      have existsMatch : 0 < n := by
        have h : dist u v js ≤ js.length := by
          clear ih enough small
          induction js with
          | nil => exact Nat.le_refl 0
          | cons i is h => simp only [dist, List.length_cons]; split <;> omega
        omega
      obtain ⟨ds, sub, len, agree⟩ := ih (n - 1) (by omega)
      refine ⟨j :: ds, .keep sub, by simp only [List.length_cons]; omega, ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with hij | h
      · exact hij.symm ▸ e
      · exact agree i h

theorem countMatches [DecidableEq A] (u v : I → A) {ds js : List I}
    (sub : Select ds js) (agree : ∀ j ∈ ds, u j = v j) :
    ds.length + dist u v js ≤ js.length := by
  induction sub with
  | empty => exact Nat.le_refl 0
  | drop _ ih =>
    have bound := ih agree
    simp only [dist, List.length_cons]
    split <;> omega
  | @keep j ds js _ ih =>
    have e := agree j (by simp)
    have bound := ih (fun i hi => agree i (List.mem_cons.mpr (Or.inr hi)))
    simp only [dist, List.length_cons, if_pos e]
    omega

def WitnessTest (k : Nat) : Prop :=
  ∀ x ∈ S.support, ∀ y ∈ S.support, ∀ i : Bool,
    S.witness i x = S.witness i y →
    ∀ ds, Select ds S.nodes → ds.length = k - 1 →
    (∀ j ∈ ds, S.outer x j = S.outer y j) → S.label x = S.label y

theorem witnessIffDistance [DecidableEq A] (k : Nat) (hk : 1 ≤ k)
    (size : S.nodes.length + 3 = 2 * S.f + k) :
    WitnessTest S k ↔ Separated S := by
  constructor
  · intro test x hx y hy i unequal same
    by_cases far : 2 * S.f - 1 ≤ dist (S.outer x) (S.outer y) S.nodes
    · exact far
    · obtain ⟨ds, sub, len, agree⟩ :=
        extract (S.outer x) (S.outer y) S.nodes (k - 1) (by omega)
      exact False.elim (unequal (test x hx y hy i same ds sub len agree))
  · intro sep x hx y hy i same ds sub len agree
    by_cases e : S.label x = S.label y
    · exact e
    · have low := sep x hx y hy i e same
      have high := countMatches _ _ sub agree
      omega

/-- Search the prescribed support order, returning the first qualifying label. -/
def search [DecidableEq A] (i : Bool) (w : A) (r : I → A) : List X → L
  | [] => S.defaultLabel
  | y :: ys =>
    if S.witness i y = w ∧ dist (S.outer y) r S.nodes ≤ S.f - 1
    then S.label y
    else search i w r ys

theorem recover [DecidableEq A] (sep : Separated S)
    (x : X) (hx : x ∈ S.support) (i : Bool) (r : I → A)
    (close : dist (S.outer x) r S.nodes ≤ S.f - 1) :
    search S i (S.witness i x) r S.support = S.label x := by
  suffices works : ∀ ys : List X, x ∈ ys → (∀ y ∈ ys, y ∈ S.support) →
      search S i (S.witness i x) r ys = S.label x from
    works S.support hx (fun _ h => h)
  intro ys
  induction ys with
  | nil => simp
  | cons y ys ih =>
    intro hx' sub
    simp only [search]
    split
    · next h =>
      by_cases e : S.label x = S.label y
      · exact e.symm
      · have lower := sep x hx y (sub y (by simp)) i e h.1.symm
        have upper := two_discrepancies (S.outer x) (S.outer y) r S.nodes
        have pos := S.positive
        omega
    · next h =>
      apply ih
      · rcases List.mem_cons.mp hx' with hxy | hm
        · subst y
          exact False.elim (h ⟨rfl, close⟩)
        · exact hm
      · exact fun z hz => sub z (List.mem_cons.mpr (Or.inr hz))

/-- P ranges over the honest nonleaders in this execution, including any
honest witnesses. For honest witnesses, 'heard' is their direct round-one
message. Faulty senders' fields at different recipients are unconstrained.
Honest leaders decide the true label locally. -/
structure Run (S : Source X I A L) (P : Type) where
  x : X
  supported : x ∈ S.support
  leaderOK : Bool
  witnessOK : Bool → Bool
  outerOK : I → Bool
  localBound : bad leaderOK + bad (witnessOK false) + bad (witnessOK true) ≤ 1
  totalBound : bad leaderOK + bad (witnessOK false) + bad (witnessOK true)
    + faults outerOK S.nodes ≤ S.f
  direct : P → L
  heard : Bool → L
  witnessReport : P → Bool → A
  outerReport : P → I → A
  echo : P → Bool → L
  leaderSends : leaderOK = true → ∀ p, direct p = S.label x
  leaderToWitness : leaderOK = true → ∀ i, witnessOK i = true → heard i = S.label x
  witnessSends : ∀ p i, witnessOK i = true → witnessReport p i = S.witness i x
  outerSends : ∀ p j, outerOK j = true → outerReport p j = S.outer x j
  relays : ∀ p i, witnessOK i = true → echo p i = heard i

variable {S} (E : Run S P)

/-- On a split, choose 3 if that echo matches the direct leader report.
Otherwise choose 2, covering also the case where neither matches. -/
def pick [DecidableEq L] (p : P) : Bool :=
  if E.echo p true = E.direct p then true else false

def decision [DecidableEq A] [DecidableEq L] (p : P) : L :=
  if E.echo p false = E.echo p true then E.echo p false
  else search S (pick E p) (E.witnessReport p (pick E p)) (E.outerReport p) S.support

theorem correctEcho (p : P) (hl : E.leaderOK = true) (i : Bool)
    (hi : E.witnessOK i = true) : E.echo p i = S.label E.x :=
  (E.relays p i hi).trans (E.leaderToWitness hl i hi)

theorem splitDecision [DecidableEq A] [DecidableEq L] (sep : Separated S)
    (p : P) (splitEcho : E.echo p false ≠ E.echo p true) :
    decision E p = S.label E.x := by
  have fault : 1 ≤ bad E.leaderOK + bad (E.witnessOK false) + bad (E.witnessOK true) := by
    cases hl : E.leaderOK <;> cases h₂ : E.witnessOK false <;>
      cases h₃ : E.witnessOK true <;> try decide
    exact False.elim (splitEcho ((correctEcho E p hl false h₂).trans
      (correctEcho E p hl true h₃).symm))
  have good : E.witnessOK (pick E p) = true := by
    have budget := E.localBound
    unfold pick
    split
    · next matched =>
      cases h₃ : E.witnessOK true with
      | true => rfl
      | false =>
        have both : E.leaderOK = true ∧ E.witnessOK false = true := by
          cases hl : E.leaderOK <;> cases h₂ : E.witnessOK false <;>
            simp [bad, hl, h₂, h₃] at budget ⊢
        have left := correctEcho E p both.1 false both.2
        exact False.elim (splitEcho (left.trans (matched.trans (E.leaderSends both.1 p)).symm))
    · next missed =>
      cases h₂ : E.witnessOK false with
      | true => rfl
      | false =>
        have both : E.leaderOK = true ∧ E.witnessOK true = true := by
          cases hl : E.leaderOK <;> cases h₃ : E.witnessOK true <;>
            simp [bad, hl, h₂, h₃] at budget ⊢
        exact False.elim (missed ((correctEcho E p both.1 true both.2).trans
          (E.leaderSends both.1 p).symm))
  have close := discrepancy (S.outer E.x) (E.outerReport p) E.outerOK
    (fun j h => (E.outerSends p j h).symm) S.nodes
  have budget := E.totalBound
  unfold decision
  rw [if_neg splitEcho, E.witnessSends p _ good]
  exact recover S sep E.x E.supported _ _ (by omega)

/-- Common decision of all honest nonleaders, equal to the honest leader's
decision whenever the leader is honest. The value may differ from the true
label only when a faulty leader sends the same value to both witnesses. -/
theorem echoCorrect [DecidableEq A] [DecidableEq L] (sep : Separated S) :
    ∃ d : L, (E.leaderOK = true → d = S.label E.x) ∧ ∀ p, decision E p = d := by
  have budget := E.localBound
  cases hl : E.leaderOK with
  | true =>
    refine ⟨S.label E.x, fun _ => rfl, ?_⟩
    intro p
    by_cases eq : E.echo p false = E.echo p true
    · unfold decision
      rw [if_pos eq]
      cases h₂ : E.witnessOK false with
      | true => exact correctEcho E p hl false h₂
      | false =>
        have h₃ : E.witnessOK true = true := by
          cases h : E.witnessOK true <;> simp [hl, h₂, h, bad] at budget ⊢
        exact eq.trans (correctEcho E p hl true h₃)
    · exact splitDecision E sep p eq
  | false =>
    have both : E.witnessOK false = true ∧ E.witnessOK true = true := by
      cases h₂ : E.witnessOK false <;> cases h₃ : E.witnessOK true <;>
        simp [bad, hl, h₂, h₃] at budget ⊢
    by_cases eq : E.heard false = E.heard true
    · refine ⟨E.heard false, by simp, ?_⟩
      intro p
      simp only [decision, E.relays p false both.1, E.relays p true both.2, eq, if_true]
    · refine ⟨S.label E.x, by simp, ?_⟩
      intro p
      apply splitDecision E sep
      rw [E.relays p false both.1, E.relays p true both.2]
      exact eq

/-- Achievability implication using the witness test from the main theorem. -/
theorem layeredAchievability [DecidableEq A] [DecidableEq L] (k : Nat)
    (hk : 1 ≤ k) (size : S.nodes.length + 3 = 2 * S.f + k)
    (test : WitnessTest S k) :
    ∃ d : L, (E.leaderOK = true → d = S.label E.x) ∧ ∀ p, decision E p = d :=
  echoCorrect E ((witnessIffDistance S k hk size).mp test)

#print axioms witnessIffDistance
#print axioms recover
#print axioms splitDecision
#print axioms echoCorrect
#print axioms layeredAchievability

end LayeredEcho
