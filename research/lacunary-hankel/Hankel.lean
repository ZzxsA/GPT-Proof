import Std

/-!
# Polynomial recovery and specialization in the four-column example
Formalization by GPT. Thanks to Mo Li and Ziwei Hong.

An input is the coefficient sequence of a vector polynomial.
Only degrees 2 through N+1 of the first three output polynomials
and 0 through N-1 of the fourth are needed. The proof works over
any cancellative additive group, with no need for division.
-/

namespace Hankel

structure Four (G : Type) where
  a : G
  b : G
  c : G
  d : G

section Polynomial

variable {G : Type} [Add G] [OfNat G 0]

def zeroRow : Four G := ⟨0,0,0,0⟩

/-- Coefficients of C(Z)x. Negative degrees are zero. -/
def coeff (x : Nat → Four G) (i : Nat) : Four G :=
  let u := if 2 ≤ i then x (i-2) else zeroRow
  let v := if 1 ≤ i then (x (i-1)).d else 0
  let t := x i
  ⟨u.a + t.b + t.c + v,
   t.a + u.b + t.c + v,
   t.a + t.b + u.c + v,
   t.a + t.b + t.c + t.d⟩

/-- A square collection of 4N scalar observations. -/
def observe (x : Nat → Four G) (i : Nat) : Four G :=
  let hi := coeff x (i+2)
  ⟨hi.a, hi.b, hi.c, (coeff x i).d⟩

theorem recoverOne
    (left : ∀ a b c : G, a + b = a + c → b = c)
    (right : ∀ a b c : G, b + a = c + a → b = c)
    (x y : Nat → Four G) (i : Nat)
    (next : x (i+1) = y (i+1)) (later : x (i+2) = y (i+2))
    (obs : observe x i = observe y i) : x i = y i := by
  have ha := congrArg Four.a obs
  have hb := congrArg Four.b obs
  have hc := congrArg Four.c obs
  have hd := congrArg Four.d obs
  simp only [observe, coeff, show 2 ≤ i+2 by omega, show 1 ≤ i+2 by omega,
    if_true, Nat.add_sub_cancel, show i+2-1 = i+1 by omega, next, later] at ha hb hc
  change (x i).a + (x i).b + (x i).c + (x i).d =
         (y i).a + (y i).b + (y i).c + (y i).d at hd
  have ea := right _ _ _ (right _ _ _ (right _ _ _ ha))
  have eb := left _ _ _ (right _ _ _ (right _ _ _ hb))
  have ec := left _ _ _ (right _ _ _ hc)
  rw [ea, eb, ec] at hd
  have ed := left _ _ _ hd
  cases ex : x i
  cases ey : y i
  simp only [ex, ey] at ea eb ec ed
  rw [ea, eb, ec, ed]

theorem recover
    (left : ∀ a b c : G, a + b = a + c → b = c)
    (right : ∀ a b c : G, b + a = c + a → b = c)
    (N : Nat) (x y : Nat → Four G)
    (tail : ∀ i, N ≤ i → x i = y i)
    (seen : ∀ i, i < N → observe x i = observe y i) : x = y := by
  induction N with
  | zero => exact funext (fun i => tail i (Nat.zero_le i))
  | succ n ih =>
    have e := recoverOne left right x y n (tail (n+1) (by omega))
      (tail (n+2) (by omega)) (seen n (by omega))
    apply ih
    · intro i hi
      by_cases he : i = n
      · exact he.symm ▸ e
      · exact tail i (by omega)
    · exact fun i hi => seen i (by omega)

/-- Multiplication by C(Z) on finite polynomials is injective. -/
theorem polynomialInjective
    (left : ∀ a b c : G, a + b = a + c → b = c)
    (right : ∀ a b c : G, b + a = c + a → b = c)
    (N : Nat) (x y : Nat → Four G)
    (hx : ∀ i, N ≤ i → x i = zeroRow)
    (hy : ∀ i, N ≤ i → y i = zeroRow)
    (hout : ∀ i, i < N+2 → coeff x i = coeff y i) : x = y := by
  apply recover left right N x y (fun i hi => (hx i hi).trans (hy i hi).symm)
  intro i hi
  unfold observe
  rw [hout (i+2) (by omega), hout i (by omega)]

end Polynomial

/-- C(2), before multiplication by the common scalar. -/
def atTwo (x : Four Int) : Four Int :=
  ⟨4*x.a+x.b+x.c+2*x.d, x.a+4*x.b+x.c+2*x.d,
   x.a+x.b+4*x.c+2*x.d, x.a+x.b+x.c+x.d⟩

/-- The same evaluation after duplicating column two in column one. -/
def duplicate (x : Four Int) : Four Int :=
  atTwo ⟨0, x.a+x.b, x.c, x.d⟩

theorem kernelAtTwo (x : Four Int) :
    atTwo x = zeroRow ↔ ∃ t : Int, x = ⟨t,t,t,-3*t⟩ := by
  rcases x with ⟨a,b,c,d⟩
  simp only [atTwo, zeroRow, Four.mk.injEq]
  constructor
  · intro h; exact ⟨a,by omega⟩
  · rintro ⟨t,h⟩; omega

theorem kernelDuplicate (x : Four Int) :
    duplicate x = zeroRow ↔ ∃ t : Int, x = ⟨t,-t,0,0⟩ := by
  rcases x with ⟨a,b,c,d⟩
  simp only [duplicate, kernelAtTwo, Four.mk.injEq]
  constructor
  · rintro ⟨t,h⟩; exact ⟨a,by omega⟩
  · rintro ⟨t,h⟩; exact ⟨0,by omega⟩

def change (x : Four Int) : Four Int :=
  ⟨x.a,x.b+2*x.a,x.c+x.a,x.d-3*x.a⟩

def undo (x : Four Int) : Four Int :=
  ⟨x.a,x.b-2*x.a,x.c-x.a,x.d+3*x.a⟩

theorem unimodularChange (x : Four Int) :
    undo (change x) = x ∧ change (undo x) = x ∧ atTwo (change x) = duplicate x := by
  cases x
  simp only [change, undo, atTwo, duplicate, Four.mk.injEq]
  repeat' first | constructor | omega

#print axioms recover
#print axioms polynomialInjective
#print axioms kernelAtTwo
#print axioms kernelDuplicate
#print axioms unimodularChange

end Hankel
