import Init

/-!
# The common-function theorem for IT-BFT

Run with Lean 4 using the standard library alone, e.g. lean Bridge.lean.

The type Ω consists of supported source points. A model specifies the
observation at each node, the three designated nodes, and the test size k.
A field may have a different alphabet at each node.

This file proves the intersection of the source tests and the two maximal
common-function identities of Section IV. The protocol converses and
decoders connecting those tests to Byzantine executions are separate
mathematical results. There is no probability or entropy calculation here.
The statements apply in particular to every finite source support.
-/

set_option autoImplicit false
namespace ITBFT

variable {Ω I A B C D : Type}

/-- A decoder of G can return F on every supported point. -/
def Factors (F : Ω → A) (G : Ω → B) : Prop :=
  ∃ decode : B → A, ∀ x, F x = decode (G x)

/-- A maximal deterministic common function is recoverable from either
argument individually. It in turn determines every common function. -/
def GreatestCommon (K : Ω → D) (G : Ω → B) (H : Ω → C) : Prop :=
  (Factors K G ∧ Factors K H) ∧
  ∀ (E : Type) (F : Ω → E), (Factors F G ∧ Factors F H) → Factors F K

/-- A support edge forces equal answers at its endpoints. -/
def Respects (R : Ω → Ω → Prop) (F : Ω → A) : Prop :=
  ∀ x y, R x y → F x = F y

/-- Quot identifies endpoints of each edge, hence also endpoints of paths.
No representative or numbering of connected components is needed. -/
def component (R : Ω → Ω → Prop) (x : Ω) : Quot R := Quot.mk R x

theorem component_iff (R : Ω → Ω → Prop) (F : Ω → A) :
    Factors F (component R) ↔ Respects R F := by
  constructor
  · intro h
    obtain ⟨decode, hd⟩ := h
    intro x y hxy
    have heq : component R x = component R y := Quot.sound hxy
    exact (hd x).trans ((congrArg decode heq).trans (hd y).symm)
  · intro h
    exact ⟨Quot.lift F h, fun _ => rfl⟩

/-- Convert fibre constancy to an actual decoder on a raw alphabet.
The support point x₀ supplies a default output for unused input symbols.
Choice is only used to select preimages where a preimage exists. -/
theorem decoder_iff (x₀ : Ω) (F : Ω → A) (G : Ω → B) :
    Factors F G ↔ ∀ x y, G x = G y → F x = F y := by
  constructor
  · intro h
    obtain ⟨decode, hd⟩ := h
    intro x y hxy
    exact (hd x).trans ((congrArg decode hxy).trans (hd y).symm)
  · intro h
    letI : DecidablePred (fun b => ∃ x, G x = b) := fun _ => Classical.propDecidable _
    let decode : B → A := fun b =>
      if hb : ∃ x, G x = b then F (Classical.choose hb) else F x₀
    refine ⟨decode, ?_⟩
    intro x
    have hx : ∃ w, G w = G x := ⟨x, rfl⟩
    dsimp only [decode]
    rw [dif_pos hx]
    exact h x (Classical.choose hx) (Classical.choose_spec hx).symm

structure Model (Ω I : Type) where
  alphabet : I → Type
  obs : (i : I) → Ω → alphabet i
  leader : I
  witness₂ : I
  witness₃ : I
  k : Nat

namespace Model

variable (M : Model Ω I)

/-- S has exactly k members. An injective enumeration covers precisely S. -/
def allK (S : I → Prop) : Prop :=
  ∃ e : Fin M.k → I,
    (∀ i j, e i = e j → i = j) ∧ (∀ i, S i ↔ ∃ j, e j = i)

/-- For the three distinct nodes 1, 2, 3 of the paper, these are precisely
one witness and k−1 nodes outside the committee. Inclusion among all
k-subsets follows directly, with no combinatorial hypothesis to assume. -/
def layeredK (S : I → Prop) : Prop :=
  M.allK S ∧ ¬ S M.leader ∧
    ((S M.witness₂ ∧ ¬ S M.witness₃) ∨ (S M.witness₃ ∧ ¬ S M.witness₂))

def Agrees (S : I → Prop) (x y : Ω) : Prop :=
  ∀ i, S i → M.obs i x = M.obs i y

def Passes (groups : (I → Prop) → Prop) (F : Ω → A) : Prop :=
  ∀ S, groups S → ∀ x y, M.Agrees S x y → F x = F y

def LeaderTarget (F : Ω → A) : Prop :=
  ∀ x y, M.obs M.leader x = M.obs M.leader y → F x = F y

def Layered (F : Ω → A) : Prop := M.LeaderTarget F ∧ M.Passes M.layeredK F
def Designated (F : Ω → A) : Prop := M.LeaderTarget F ∧ M.Passes M.allK F
def Leaderless (F : Ω → A) : Prop := M.Passes M.allK F

/-- The target classes intersect exactly at the designated model. -/
theorem intersection (F : Ω → A) :
    M.Designated F ↔ M.Layered F ∧ M.Leaderless F := by
  constructor
  · intro h
    exact ⟨⟨h.1, fun S hS => h.2 S hS.1⟩, h.2⟩
  · intro h
    exact ⟨h.1.1, h.2⟩

def edge (groups : (I → Prop) → Prop) (x y : Ω) : Prop :=
  ∃ S, groups S ∧ M.Agrees S x y

def leaderEdge (groups : (I → Prop) → Prop) (x y : Ω) : Prop :=
  M.obs M.leader x = M.obs M.leader y ∨ M.edge groups x y

theorem edge_iff (groups : (I → Prop) → Prop) (F : Ω → A) :
    Respects (M.edge groups) F ↔ M.Passes groups F := by
  constructor
  · intro h S hS x y he
    exact h x y ⟨S, hS, he⟩
  · intro h x y he
    obtain ⟨S, hS, hagree⟩ := he
    exact h S hS x y hagree

theorem leaderEdge_iff (groups : (I → Prop) → Prop) (F : Ω → A) :
    Respects (M.leaderEdge groups) F ↔ M.LeaderTarget F ∧ M.Passes groups F := by
  constructor
  · intro h
    exact ⟨fun x y he => h x y (Or.inl he),
      fun S hS x y he => h x y (Or.inr ⟨S, hS, he⟩)⟩
  · intro h x y he
    exact Or.elim he (h.1 x y) ((M.edge_iff groups F).mpr h.2 x y)

/-- Canonical labels from the three support graphs. -/
def Klay := component (M.leaderEdge M.layeredK)
def Kdes := component (M.leaderEdge M.allK)
def Kfree := component (M.edge M.allK)

theorem layered_iff (F : Ω → A) : Factors F M.Klay ↔ M.Layered F :=
  (component_iff (M.leaderEdge M.layeredK) F).trans (M.leaderEdge_iff M.layeredK F)

theorem designated_iff (F : Ω → A) : Factors F M.Kdes ↔ M.Designated F :=
  (component_iff (M.leaderEdge M.allK) F).trans (M.leaderEdge_iff M.allK F)

theorem leaderless_iff (F : Ω → A) : Factors F M.Kfree ↔ M.Leaderless F :=
  (component_iff (M.edge M.allK) F).trans (M.edge_iff M.allK F)

theorem bridge (F : Ω → A) :
    Factors F M.Kdes ↔ Factors F M.Klay ∧ Factors F M.Kfree :=
  (M.designated_iff F).trans ((M.intersection F).trans
    (and_congr (M.layered_iff F).symm (M.leaderless_iff F).symm))

/-- The first identity, entirely at the level of canonical labels. -/
theorem common_of_optimal : GreatestCommon M.Kdes M.Klay M.Kfree :=
  ⟨(M.bridge M.Kdes).mp ⟨id, fun _ => rfl⟩, fun _ F => (M.bridge F).mpr⟩

/-- A supported point always exists for a finite probability distribution. -/
theorem bridge_source (x₀ : Ω) (F : Ω → A) :
    Factors F M.Kdes ↔ Factors F (M.obs M.leader) ∧ Factors F M.Kfree :=
  (M.designated_iff F).trans
    (and_congr (decoder_iff x₀ F (M.obs M.leader)).symm (M.leaderless_iff F).symm)

/-- The second identity uses the original leader observation as one input. -/
theorem common_of_source (x₀ : Ω) :
    GreatestCommon M.Kdes (M.obs M.leader) M.Kfree :=
  ⟨(M.bridge_source x₀ M.Kdes).mp ⟨id, fun _ => rfl⟩,
    fun _ F => (M.bridge_source x₀ F).mpr⟩

end Model
end ITBFT

#print axioms ITBFT.Model.intersection
#print axioms ITBFT.Model.common_of_optimal
#print axioms ITBFT.Model.common_of_source
