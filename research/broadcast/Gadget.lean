import TowerGraph
namespace Broadcast
set_option maxHeartbeats 1000000
variable {n k r : Nat}
abbrev Core (n k r : Nat) := Fin n × Fin (r/2+1) × Fin k

-- Every port has height 0. Private layers meet at the central edge or layer.
def link {n k r : Nat} (a b : Core n k r) : Prop :=
  (a.1 = b.1 ∨ r ≤ a.2.1.val + b.2.1.val + 1) ∧
    a.2.1.val ≤ b.2.1.val+1 ∧ b.2.1.val ≤ a.2.1.val+1

def root (hk : k>0) (r : Nat) (p : Fin n) : Core n k r :=
  (p,⟨0,by omega⟩,⟨0,hk⟩)

def lane (i : Fin n) (a b : Core n k r) : Prop :=
  i.val = if a.2.1.val = 0 then
    (if b.2.1.val = 0 then a.1.val else b.2.2.val) else a.2.2.val

def paint (f : Fin n → Nat) (v : Core n k r) :=
  max v.2.1.val (min (r-v.2.1.val) (f v.1))

theorem lip (f : Fin n → Nat) (a b : Core n k r) (h : link (r:=r) a b) :
    paint (r:=r) f a ≤ paint (r:=r) f b + 1 := by
  unfold paint
  rcases h with ⟨h|h,h1,h2⟩
  · rw [h]; omega
  · omega

theorem coreFan (hk : k>0) (hr : r>0) (hn : k ≤ n)
    : Painted (n:=n) (link (r:=r)) (root hk r) k r := by
  let p : Fin k → Fin n := fun i => ⟨i.val,by omega⟩
  refine ⟨lane (r:=r),?_,?_⟩
  · intro i j a b h1 h2
    exact Fin.ext (h1.trans h2.symm)
  intro v
  refine ⟨p,?_,?_⟩
  · intro a b h
    exact Fin.ext (congrArg (@Fin.val n) h)
  intro i
  let F : Core n k r → Core n k r → Prop :=
    fun a b => link (r:=r) a b ∧ lane (r:=r) (p i) a b
  let up : Nat → Core n k r := fun j =>
    (p i,⟨min j (r/2),by omega⟩,if j=0 then ⟨0,hk⟩ else i)
  let s := r-r/2-1
  let down : Nat → Core n k r := fun j =>
    (v.1,⟨s-j,by dsimp [s]; omega⟩,i)
  have ascend : ∀ j ≤ r/2, Reach F (root hk r (p i)) (up j) j := by
    intro j
    induction j with
    | zero => intro; simp [up,root]; exact .start
    | succ j ih =>
      intro le
      refine .step (ih (by omega)) ?_
      by_cases hj : j=0
      · subst j; simp [F,link,lane,p,up,Nat.min_eq_left (show 1 ≤ r/2 by omega)]
      · simp [F,link,lane,p,up,hj,Nat.min_eq_left le,Nat.min_eq_left (show j ≤ r/2 by omega)]; omega
  have apex := ascend (r/2) (by omega)
  by_cases high : s ≤ v.2.1.val
  · have endStep : F (up (r/2)) v := by
      constructor
      · simp only [link,up,Nat.min_self]; dsimp [s] at high; omega
      · by_cases hz : r/2=0
        · have vz : v.2.1.val=0 := by omega
          simp [lane,p,up,hz,vz]
        · simp [lane,p,up,hz]
    exact (Reach.step apex endStep).pad (by omega)
  have pos : 0<r/2 := by dsimp [s] at high; omega
  have top : Reach F (root hk r (p i)) (down 0) (r/2+1) := by
    refine .step apex ?_
    constructor
    · simp only [link,up,down,Nat.min_self]; dsimp [s]; omega
    · simp [lane,p,up,down,Nat.ne_of_gt pos]
  have descend : ∀ j < s, Reach F (root hk r (p i)) (down j) (r/2+1+j) := by
    intro j
    induction j with
    | zero => intro; exact top
    | succ j ih =>
      intro hj
      refine .step (ih (by omega)) ?_
      simp [F,link,lane,p,down,show s-j≠0 by omega]; omega
  have drop := descend (s-v.2.1.val-1) (by omega)
  have final : F (down (s-v.2.1.val-1)) v := by
    have h : s - (s - v.2.1.val-1) = v.2.1.val+1 := by omega
    simp [F,link,lane,p,down,h]; omega
  exact (Reach.step drop final).pad (by dsimp [s]; omega)

abbrev Image {V W : Type} (e : V → W) (y : W) := ∃ x, e x=y

def External {V W : Type} (E : W → W → Prop) (e : V → W) (p : Fin n → V) :=
  ∃ a : W → W, ∀ u v, E u v → ¬Image e u → Image e v →
    (∃ i, e (p i)=v) ∧ u=a v

theorem makeExternal {V W : Type} {p : Fin n → V} {e : V → W} {E : W → W → Prop}
    (he : Inj e) (hp : Inj p) (a : Fin n → W)
    (h : ∀ u v, E u v → ¬Image e u → Image e v → ∃ i, e (p i)=v ∧ u=a i) :
    External E e p := by
  letI := Classical.propDecidable
  let f : W → W := fun y => if hy : ∃ i, e (p i)=y then a (Classical.choose hy) else y
  refine ⟨f,?_⟩
  intro u v huv no yes
  obtain ⟨i,hv,hu⟩ := h u v huv no yes
  have hvv : ∃ i, e (p i)=v := ⟨i,hv⟩
  refine ⟨hvv,?_⟩
  dsimp [f]
  rw [dif_pos hvv]
  have eq : i=Classical.choose hvv :=
    hp (he (hv.trans (Classical.choose_spec hvv).symm))
  exact hu.trans (congrArg a eq)

structure Block (k : Nat) (ws : List Nat) where
  V : Type
  finite : SmallType V
  E : V → V → Prop
  symm : ∀ a b, E a b → E b a
  port : Fin (need k ws) → V
  distinct : ws ≠ [] → Inj port
  potential : ∀ f : Fin (need k ws) → Nat, (∀ i, f i ≤ ws.length) →
    ∃ g : V → Nat, (∀ a b, E a b → g a ≤ g b + 1) ∧ ∀ i, g (port i)=f i
  fan : Painted E port k ws.length
  nested : ∀ {W : Type} (F : W → W → Prop) (e : V → W), Inj e →
    (∀ x y, F (e x) (e y) → E x y) →
    (ws ≠ [] → External F e port) → Tower F k ws (Image e)

theorem baseBlock (k : Nat) : Nonempty (Block k []) := by
  refine ⟨⟨Unit,⟨[()],by intro u; cases u; simp⟩,fun _ _ => False,
    fun _ _ h => h,fun _ => (),by simp,?_,?_,?_⟩⟩
  · intro f bd
    refine ⟨fun _ => 0,fun _ _ _ => by exact Nat.zero_le _,?_⟩
    intro i
    have h := bd i
    simp at h
    exact h.symm
  · refine ⟨fun _ _ _ => False,?_,?_⟩
    · intro i j a b e; contradiction
    · intro v
      cases v
      refine ⟨fun x => x,fun {_ _} h => h,?_⟩
      intro i; exact .start
  · intro W F e _ _ _
    rw [Tower]
    exact ⟨e (),(),rfl⟩

theorem separate {V W : Type} {E : V → V → Prop} {F : W → W → Prop}
    {e : V → W} (he : Inj e) (inside : ∀ x y, F (e x) (e y) → E x y)
    (g : V → Nat) (lipg : ∀ x y, E x y → g x ≤ g y + 1)
    (x : V) (d : Nat) (y : W)
    (walk : Walk F (Image e) (e x) y d) :
    ∀ z, e z=y → g x ≤ g z+d := by
  induction walk with
  | base _ =>
    intro z hz
    rw [he hz]
    omega
  | @step c b d old edge _ ih =>
    intro z hz
    have hb : Image e b := by
      cases old with
      | base h => exact h
      | step _ _ h => exact h
    obtain ⟨u,rfl⟩ := hb
    rw [← hz] at edge
    have h1 := ih u rfl
    have h2 := lipg u z (inside u z edge)
    omega
