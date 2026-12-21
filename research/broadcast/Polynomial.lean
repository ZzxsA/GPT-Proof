import TowerGraph
namespace Broadcast

/- Elementary polynomial evaluation. In order to work with Std alone we
   list precisely the algebraic laws required. Every field satisfies them.
   No assumption about codes or interpolation is made. -/
structure Arithmetic (A : Type) where
  zero : A
  add : A → A → A
  mul : A → A → A
  sub : A → A → A
  add_zero : ∀ a, add a zero = a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_cancel : ∀ a b c, add a b = add a c → b = c
  add_cancel' : ∀ a b c, add a c = add b c → a = b
  mul_zero : ∀ a, mul a zero = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  sub_restore : ∀ a x, add a (sub x a) = x
  mul_cancel : ∀ x a b c, x ≠ a → mul (sub x a) b = mul (sub x a) c → b = c

namespace Arithmetic
variable {A : Type} (F : Arithmetic A)

theorem expand (c x a b y : A) :
    F.add c (F.mul x (F.add b (F.mul (F.sub x a) y))) =
    F.add (F.add c (F.mul a b)) (F.mul (F.sub x a) (F.add b (F.mul x y))) := by
  have hx : F.add (F.mul a b) (F.mul (F.sub x a) b) = F.mul x b := by
    rw [F.mul_comm a b,F.mul_comm (F.sub x a) b,← F.mul_add,F.sub_restore,F.mul_comm b x]
  rw [F.mul_add,F.mul_add,F.add_assoc,← F.add_assoc (F.mul a b),hx]
  rw [← F.mul_assoc, F.mul_comm x (F.sub x a), F.mul_assoc]

def ev : (n : Nat) → (Fin n → A) → A → A
  | 0,_,_ => F.zero
  | n+1,c,x => F.add (c 0) (F.mul x (ev n (fun i => c i.succ) x))

/-- Coefficients of (p(X)-p(a))/(X-a), obtained by synthetic division. -/
def quotient : (n : Nat) → (Fin (n+1) → A) → A → Fin n → A
  | 0,_,_ => fun i => Fin.elim0 i
  | n+1,c,a => addHead (F.ev (n+1) (fun i => c i.succ) a)
      (quotient n (fun i => c i.succ) a)

theorem ev_succ (n : Nat) (c : Fin (n+1) → A) (x : A) :
    F.ev (n+1) c x = F.add (c 0) (F.mul x (F.ev n (fun i => c i.succ) x)) := by
  rw [ev]

theorem identity (n : Nat) (c : Fin (n+1) → A) (a x : A) :
    F.ev (n+1) c x =
      F.add (F.ev (n+1) c a) (F.mul (F.sub x a) (F.ev n (F.quotient n c a) x)) := by
  induction n with
  | zero => simp [ev,F.mul_zero,F.add_zero]
  | succ n ih =>
    rw [ev_succ F (n+1) c x,ev_succ F (n+1) c a,ev_succ F n (F.quotient _ c a) x]
    rw [ih (fun i => c i.succ)]
    simp only [quotient,addHead,Fin.cases_zero,Fin.cases_succ]
    exact F.expand _ _ _ _ _

theorem recover (n : Nat) (a : A) (c d : Fin (n+1) → A)
    (root : F.ev (n+1) c a = F.ev (n+1) d a)
    (eq : F.quotient n c a = F.quotient n d a) : c=d := by
  induction n with
  | zero =>
    simp [ev,F.mul_zero,F.add_zero] at root
    funext i
    cases i using Fin.cases with
    | zero => exact root
    | succ i => exact Fin.elim0 i
  | succ n ih =>
    have h := congrFun eq 0
    simp only [quotient,addHead,Fin.cases_zero] at h
    have ht : F.quotient n (fun i => c i.succ) a =
        F.quotient n (fun i => d i.succ) a := by
      funext i
      have he := congrFun eq i.succ
      simpa only [quotient,addHead,Fin.cases_succ] using he
    have tail := ih _ _ h ht
    funext i
    cases i using Fin.cases with
    | zero =>
      rw [ev_succ F _ c,ev_succ F _ d,h] at root
      exact F.add_cancel' _ _ _ root
    | succ i => exact congrFun tail i

/-- k distinct evaluations determine all k coefficients. -/
theorem interpolate (k : Nat) (p : Fin k → A) (hp : Inj p)
    (c d : Fin k → A) (same : ∀ i, F.ev k c (p i) = F.ev k d (p i)) : c=d := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    apply F.recover n (p 0) c d (same 0)
    apply ih (fun i => p i.succ) (by intro i j h; exact Fin.succ_inj.mp (hp h))
    intro i
    have eq := same i.succ
    rw [F.identity n c (p 0),F.identity n d (p 0),same 0] at eq
    have ne : p i.succ ≠ p 0 := fun h => Fin.succ_ne_zero i (hp h)
    exact F.mul_cancel _ _ _ _ ne (F.add_cancel _ _ _ eq)

#print axioms interpolate
end Arithmetic
end Broadcast
