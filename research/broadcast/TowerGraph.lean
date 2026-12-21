import Lower

/- A finite graph construction. Undirected edges are given as a symmetric
   relation. Local loops in intermediate blocks mean waiting. They are
   removed in the final graph. -/
namespace Broadcast
set_option maxHeartbeats 1000000
variable {A B V W : Type} {m n k r t : Nat}

def Inj (f : A → B) := ∀ ⦃a b⦄, f a = f b → a = b
def SmallType (A : Type) := ∃ xs : List A, ∀ a : A, a ∈ xs

def fins : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (fins n).map Fin.succ

theorem finsLen (n : Nat) : (fins n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fins,ih]

theorem inFins (x : Fin n) : x ∈ fins n := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    rw [fins]
    cases x using Fin.cases with
    | zero => simp
    | succ x => exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,ih x,rfl⟩))

theorem ndMap (f : A → B) (h : Inj f) (l : List A) (nd : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih rest⟩
    intro mem
    obtain ⟨y,hy,e⟩ := List.mem_map.mp mem
    exact hx (h e ▸ hy)

theorem finsND (n : Nat) : (fins n).Nodup := by
  induction n with
  | zero => simp [fins]
  | succ n ih =>
    rw [fins,List.nodup_cons]
    refine ⟨?_,ndMap Fin.succ (by intro a b h; exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))) _ ih⟩
    intro hm
    obtain ⟨y,_,e⟩ := List.mem_map.mp hm
    exact Nat.noConfusion (show y.val+1 = 0 from congrArg Fin.val e)

theorem injGet (l : List A) (nd : l.Nodup) : Inj l.get := by
  induction l with
  | nil => intro a; exact Fin.elim0 a
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := List.nodup_cons.mp nd
    intro a b
    change Fin (xs.length+1) at a b
    cases a using Fin.cases <;> cases b using Fin.cases
    · intro; rfl
    · rename_i j
      intro h
      change x = xs.get j at h
      exact False.elim (hx (h.symm ▸ xs.get_mem _ j.isLt))
    · rename_i i
      intro h
      change xs.get i = x at h
      exact False.elim (hx (h ▸ xs.get_mem _ i.isLt))
    · rename_i i j
      intro h
      exact congrArg Fin.succ (ih rest (a:=i) (b:=j) h)

theorem smFin (n : Nat) : SmallType (Fin n) := ⟨_,@inFins n⟩

theorem smProd (a : SmallType A) (b : SmallType B) : SmallType (A × B) := by
  obtain ⟨xs,hx⟩ := a
  obtain ⟨ys,hy⟩ := b
  refine ⟨xs.bind (fun x => ys.map (fun y => (x,y))),?_⟩
  rintro ⟨x,y⟩
  exact List.mem_bind.mpr ⟨x,hx _,List.mem_map.mpr ⟨y,hy _,rfl⟩⟩

theorem smSum (a : SmallType A) (b : SmallType B) : SmallType (A ⊕ B) := by
  obtain ⟨xs,hx⟩ := a
  obtain ⟨ys,hy⟩ := b
  refine ⟨xs.map Sum.inl ++ ys.map Sum.inr,?_⟩
  rintro (x|y)
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x,hx _,rfl⟩))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨y,hy _,rfl⟩))

theorem smSub (a : SmallType A) (P : A → Prop) : SmallType {x // P x} := by
  letI := Classical.propDecidable
  obtain ⟨xs,hx⟩ := a
  refine ⟨xs.filterMap (fun x => if h : P x then some ⟨x,h⟩ else none),?_⟩
  rintro ⟨x,h⟩
  exact List.mem_filterMap.mpr ⟨x,hx _,by simp [h]⟩

def addHead (a : A) (f : Fin n → A) : Fin (n+1) → A := Fin.cases a f

theorem smFun (a : SmallType A) (n : Nat) : SmallType (Fin n → A) := by
  induction n with
  | zero =>
    refine ⟨[fun x => Fin.elim0 x],?_⟩
    intro f
    exact List.mem_singleton.mpr (funext fun x => Fin.elim0 x)
  | succ n ih =>
    obtain ⟨l,h⟩ := smProd a ih
    refine ⟨l.map (fun p => addHead p.1 p.2),?_⟩
    intro f
    refine List.mem_map.mpr ⟨(f 0,fun x => f x.succ),h _,?_⟩
    funext i
    cases i using Fin.cases <;> rfl

abbrev Sel (n m : Nat) := {f : Fin m → Fin n // Inj f}

theorem chooseSel {port : Fin n → V} {Q : List V}
    (nd : Q.Nodup) (sub : Q ⊆ (fins n).map port) (len : Q.length=m) :
    ∃ f : Sel n m, ∀ i, port (f.val i) ∈ Q := by
  let ix : Fin m → Fin Q.length := fun i => ⟨i.val,by omega⟩
  have ex : ∀ i : Fin m, ∃ a, port a=Q.get (ix i) := by
    intro i
    obtain ⟨a,_,ha⟩ := List.mem_map.mp (sub (Q.get_mem _ (ix i).isLt))
    exact ⟨a,ha⟩
  let f := fun i => Classical.choose (ex i)
  have hf : ∀ i, port (f i)=Q.get (ix i) := fun i => Classical.choose_spec (ex i)
  have inj : Inj f := by
    intro i j he
    have eq : ix i = ix j := injGet Q nd ((hf i).symm.trans
      ((congrArg port he).trans (hf j)))
    exact Fin.ext (congrArg (@Fin.val Q.length) eq)
  refine ⟨⟨f,inj⟩,?_⟩
  intro i
  change port (f i) ∈ Q
  rw [hf]
  exact Q.get_mem _ _

inductive Reach (E : V → V → Prop) (a : V) : V → Nat → Prop
  | start : Reach E a a 0
  | wait {b : V} {d : Nat} : Reach E a b d → Reach E a b (d+1)
  | step {b c : V} {d : Nat} : Reach E a b d → E b c → Reach E a c (d+1)

theorem Reach.pad {E : V → V → Prop} {a b : V} (p : Reach E a b n) (h : n ≤ m) :
    Reach E a b m := by
  induction m with
  | zero => rw [show n=0 by omega] at p; exact p
  | succ m ih =>
    by_cases h' : n ≤ m
    · exact .wait (ih h')
    · rw [show m+1=n by omega]; exact p

theorem Reach.extend {E : V → V → Prop} {F : W → W → Prop}
    {a b : V} {z : W} (p : Reach E a b n) (f : V → W)
    (h : ∀ u v, E u v → f u = f v ∨ F (f u) (f v))
    (first : Reach F z (f a) m) : Reach F z (f b) (m+n) := by
  induction p with
  | start => exact first
  | wait _ ih => exact .wait ih
  | @step b c d _ e ih =>
    rcases h b c e with eq|edge
    · rw [← eq]; exact .wait ih
    · exact .step ih edge

def Disj (C : Fin k → V → V → Prop) := ∀ i j a b, C i a b → C j a b → i=j

/-- One global labeling of arcs by input port. For each vertex there are
    k distinct inputs with monochromatic walks of length at most t to it. -/
def Painted (E : V → V → Prop) (port : Fin n → V) (k t : Nat) :=
  ∃ C : Fin n → V → V → Prop, Disj C ∧
    ∀ v, ∃ p : Fin k → Fin n, Inj p ∧
      ∀ i, Reach (fun a b => E a b ∧ C (p i) a b) (port (p i)) v t
end Broadcast
