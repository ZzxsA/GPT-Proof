import Uniform
import Bridge

/-!
# The bridge for operational targets

Use the network, message semantics and actual one-round decoder of Uniform.
A protected family can be any subfamily of the uniform fault family.
For that family we explicitly assume a finest feasible leader label, as
provided on finite supports by the layered characterization in the paper.
For uniform placement we construct both finest labels directly.

The proofs concern deterministic recovery on the support. Passing to
Shannon entropy is separate. No counting convention from Bridge.Model
is needed here. We only use the general component and decoder lemmas.
-/

set_option autoImplicit false
namespace ITBFT.Operational
open ITBFT.Runs ITBFT.Uniform
noncomputable section

variable {I X O L A B : Type}
variable (N : Network I) (obs : X → I → O)

def leader (x : X) : O := obs x N.leader

def Protected (family : (I → Prop) → Prop) (F : X → L) : Prop :=
  Factors F (leader N obs) ∧
  ∃ (r : Nat) (S M : Type) (π : Machine I X O S M L),
    π.obs = obs ∧ ∀ b, family b →
      (¬ b N.leader → Forces π r F b) ∧ Agrees π r b

def Free (F : X → L) : Prop := ∃ r, AllAt obs (Legal N) F r

def Designated (F : X → L) : Prop :=
  Factors F (leader N obs) ∧ ∃ r, Conditional N obs F r

def BestProtected (family : (I → Prop) → Prop) (K : X → A) : Prop :=
  Protected N obs family K ∧
  ∀ (E : Type) (F : X → E), Protected N obs family F → Factors F K

def BestFree (K : X → B) : Prop :=
  Free N obs K ∧ ∀ (E : Type) (F : X → E), Free N obs F → Factors F K

def edge (x y : X) : Prop :=
  ∃ s : I → Prop, size s N.nodes = N.k ∧ ∀ i, s i → obs x i = obs y i

def desEdge (x y : X) : Prop := leader N obs x = leader N obs y ∨ edge N obs x y

def Kfree := component (edge N obs)
def Kdes := component (desEdge N obs)

theorem edgeTest (F : X → L) : Respects (edge N obs) F ↔ AllK N obs F := by
  constructor
  · intro h s hs x y hag
    exact h x y ⟨s, hs, hag⟩
  · intro h x y he
    obtain ⟨s, hs, hag⟩ := he
    exact h s hs x y hag

/-- A supported point x₀ makes every target alphabet inhabited. -/
theorem freeTest (x₀ : X) (F : X → L) : Free N obs F ↔ AllK N obs F := by
  letI : Inhabited L := ⟨F x₀⟩
  exact (uniformPlacement N obs F).2.1

theorem freeLabel (x₀ : X) : BestFree N obs (Kfree N obs) := by
  have test (E : Type) (F : X → E) : Factors F (Kfree N obs) ↔ Free N obs F :=
    (component_iff (edge N obs) F).trans
      ((edgeTest N obs F).trans (freeTest N obs x₀ F).symm)
  exact ⟨(test _ _).mp ⟨id, fun _ => rfl⟩, fun E F => (test E F).mpr⟩

theorem desTest (x₀ : X) (F : X → L) :
    Factors F (Kdes N obs) ↔ Factors F (leader N obs) ∧ Free N obs F := by
  rw [Kdes, component_iff, decoder_iff x₀ F (leader N obs), freeTest N obs x₀ F,
    ← edgeTest N obs F]
  constructor
  · intro h
    exact ⟨fun x y e => h x y (.inl e), fun x y e => h x y (.inr e)⟩
  · intro h x y e
    exact Or.elim e (h.1 x y) (h.2 x y)

theorem designatedLabel (x₀ : X) (F : X → L) :
    Factors F (Kdes N obs) ↔ Designated N obs F := by
  letI : Inhabited L := ⟨F x₀⟩
  rw [desTest N obs x₀ F, freeTest N obs x₀ F, Designated,
    (uniformPlacement N obs F).1]

/-- The canonical designated label is implemented in one round, even
with all-execution validity. -/
theorem oneRound (x₀ : X) :
    Factors (Kdes N obs) (leader N obs) ∧ AllAt obs (Legal N) (Kdes N obs) 1 := by
  have h := (desTest N obs x₀ (Kdes N obs)).mp ⟨id, fun _ => rfl⟩
  letI : Inhabited (Quot (desEdge N obs)) := ⟨Kdes N obs x₀⟩
  exact ⟨h.1, sufficient N obs _ (distance N obs _ ((freeTest N obs x₀ _).mp h.2))⟩

variable (family : (I → Prop) → Prop)

/-- Restrict an actual all-valid protocol to the protected fault sets. -/
theorem restrictProtocol (sub : ∀ b, family b → Legal N b)
    (F : X → L) (h : Factors F (leader N obs)) (ok : Free N obs F) :
    Protected N obs family F := by
  obtain ⟨r, S, M, π, eq, runs⟩ := ok
  exact ⟨h, r, S, M, π, eq, fun b hb =>
    ⟨fun _ => (runs b (sub b hb)).1, (runs b (sub b hb)).2⟩⟩

theorem intersection (x₀ : X) (sub : ∀ b, family b → Legal N b) (F : X → L) :
    Designated N obs F ↔ Protected N obs family F ∧ Free N obs F := by
  rw [← designatedLabel N obs x₀ F, desTest N obs x₀ F]
  exact ⟨fun h => ⟨restrictProtocol N obs family sub F h.1 h.2, h.2⟩,
    fun h => ⟨h.1.1, h.2⟩⟩

theorem sourceCommon (x₀ : X) (U : X → B) (hu : BestFree N obs U) :
    GreatestCommon (Kdes N obs) (leader N obs) U := by
  have h := (desTest N obs x₀ (Kdes N obs)).mp ⟨id, fun _ => rfl⟩
  refine ⟨⟨h.1, hu.2 _ _ h.2⟩, ?_⟩
  intro E F both
  refine (desTest N obs x₀ F).mpr ⟨both.1, (freeTest N obs x₀ F).mpr ?_⟩
  intro s hs x y hag
  exact (decoder_iff x₀ F U).mp both.2 x y
    ((freeTest N obs x₀ U).mp hu.1 s hs x y hag)

/-- Neither the witness test nor existence of an optimal label for an
arbitrary protected family is assumed as an axiom. The hypothesis hp
states precisely the operational condition on the supplied label P. -/
theorem operationalCommon (x₀ : X) (sub : ∀ b, family b → Legal N b)
    (P : X → A) (U : X → B) (hp : BestProtected N obs family P)
    (hu : BestFree N obs U) : GreatestCommon (Kdes N obs) P U := by
  have h := (desTest N obs x₀ (Kdes N obs)).mp ⟨id, fun _ => rfl⟩
  have common := sourceCommon N obs x₀ U hu
  refine ⟨⟨hp.2 _ _ (restrictProtocol N obs family sub _ h.1 h.2), common.1.2⟩, ?_⟩
  intro E F both
  obtain ⟨d, hd⟩ := both.1
  obtain ⟨e, he⟩ := hp.1.1
  exact common.2 E F ⟨⟨fun z => d (e z), fun x => (hd x).trans (congrArg d (he x))⟩,
    both.2⟩

#print axioms freeLabel
#print axioms oneRound
#print axioms intersection
#print axioms sourceCommon
#print axioms operationalCommon
end
end ITBFT.Operational
