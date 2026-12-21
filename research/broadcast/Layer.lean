import Gadget
namespace Broadcast
set_option maxHeartbeats 1000000
variable {n k : Nat} {ws : List Nat}
abbrev Level (n : Nat) (D : Block k ws) :=
  Core n k (ws.length+1) ⊕ (Sel n (need k ws) × D.V)

def port (n : Nat) (hk : k>0) (D : Block k ws)
    (i : Fin n) : Level n D := Sum.inl (root hk (ws.length+1) i)

def child (D : Block k ws) (f : Sel n (need k ws)) (a : D.V) : Level n D :=
  Sum.inr (f,a)

theorem childInj (D : Block k ws) (f : Sel n (need k ws)) :
    Inj (child D f) := by
  intro a b h
  exact congrArg Prod.snd (Sum.inr.inj h)

def Edge (n : Nat) (hk : k>0) (D : Block k ws) : Level n D → Level n D → Prop
  | .inl a,.inl b => link (r:=ws.length+1) a b
  | .inl a,.inr (f,b) => ∃ i, a=root hk (ws.length+1) (f.val i) ∧ b=D.port i
  | .inr (f,b),.inl a => ∃ i, a=root hk (ws.length+1) (f.val i) ∧ b=D.port i
  | .inr (f,b),.inr (g,c) => f=g ∧ D.E b c

theorem sym (hk : k>0) (D : Block k ws) (a b : Level n D) :
    Edge n hk D a b → Edge n hk D b a := by
  rcases a with x|⟨f,u⟩ <;> rcases b with y|⟨g,v⟩ <;> intro h
  · change link (r:=ws.length+1) x y at h
    rcases h with ⟨h|h,l,u⟩
    · exact ⟨Or.inl h.symm,u,l⟩
    · exact ⟨Or.inr (by omega),u,l⟩
  · exact h
  · exact h
  · exact And.intro h.1.symm (D.symm _ _ h.2)

theorem pot (hk : k>0) (D : Block k ws) (f : Fin n → Nat) (bd : ∀ i, f i ≤ ws.length+1) :
    ∃ g : Level n D → Nat, (∀ a b, Edge n hk D a b → g a ≤ g b+1) ∧
      ∀ i, g (port n hk D i) = f i := by
  have ready := fun (u : Sel n (need k ws)) =>
    D.potential (fun i => min ws.length (f (u.val i))) (fun i => Nat.min_le_left _ _)
  let g : Level n D → Nat
    | .inl a => paint (r:=ws.length+1) f a
    | .inr (u,b) => Classical.choose (ready u) b
  have rep : ∀ i, paint (r:=ws.length+1) f (root hk (ws.length+1) i)=f i := by
    intro i; simp [paint,root,Nat.min_eq_right (bd i)]
  refine ⟨g,?_,rep⟩
  rintro (a|⟨u,x⟩) (b|⟨v,y⟩) h
  · exact lip (r:=ws.length+1) f a b h
  · obtain ⟨i,rfl,rfl⟩ := h
    change paint (r:=ws.length+1) f (root hk (ws.length+1) (v.val i)) ≤ Classical.choose (ready v) (D.port i) + 1
    rw [rep,(Classical.choose_spec (ready v)).2]
    have := bd (v.val i); omega
  · obtain ⟨i,rfl,rfl⟩ := h
    change Classical.choose (ready u) (D.port i) ≤ paint (r:=ws.length+1) f (root hk (ws.length+1) (u.val i)) + 1
    rw [rep,(Classical.choose_spec (ready u)).2]
    omega
  · change u=v ∧ D.E x y at h
    obtain ⟨rfl,he⟩ := h
    exact (Classical.choose_spec (ready u)).1 x y he

theorem levelFan (hk : k>0) (kn : k≤n) (D : Block k ws) :
    Painted (Edge n hk D) (port n hk D) k (ws.length+1) := by
  obtain ⟨C,hC,core⟩ := coreFan hk (r:=ws.length+1) (by omega) kn
  obtain ⟨B,hB,lower⟩ := D.fan
  let G : Fin n → Level n D → Level n D → Prop
    | i,.inl a,.inl b => C i a b
    | i,.inl a,.inr _ => a.1=i
    | i,.inr (f,a),.inr (_,b) => ∃ j, f.val j=i ∧ B j a b
    | _,_,_ => False
  refine ⟨G,?_,?_⟩
  · rintro i j (a|⟨f,a⟩) (b|⟨g,b⟩) e z
    · exact hC i j a b e z
    · exact Eq.trans (Eq.symm e) z
    · exact False.elim e
    · obtain ⟨q,rfl,hq⟩ := e
      obtain ⟨r,rfl,hr⟩ := z
      exact congrArg f.val (hB q r a b hq hr)
  rintro (v|⟨f,v⟩)
  · obtain ⟨p,hp,walks⟩ := core v
    refine ⟨p,hp,?_⟩
    intro i
    let H := fun a b => Edge n hk D a b ∧ G (p i) a b
    have h : Reach H (port n hk D (p i)) (.inl v) (0+(ws.length+1)) :=
      (walks i).extend Sum.inl (fun a b e => Or.inr e) .start
    exact h.pad (by omega)
  · obtain ⟨p,hp,walks⟩ := lower v
    refine ⟨fun i => f.val (p i),?_,?_⟩
    · intro i j h
      exact hp (f.property h)
    intro i
    let H := fun a b => Edge n hk D a b ∧ G (f.val (p i)) a b
    let start := port n hk D (f.val (p i))
    have first : Reach H start (child D f (D.port (p i))) 1 :=
      .step .start ⟨⟨p i,rfl,rfl⟩,rfl⟩
    have h : Reach H start (child D f v) (1+ws.length) :=
      (walks i).extend (child D f)
        (fun a b e => Or.inr ⟨⟨rfl,e.1⟩,p i,rfl,e.2⟩) first
    exact h.pad (by omega)

theorem portInj (n : Nat) (hk : k>0) (D : Block k ws) :
    Inj (port n hk D) := by
  intro i j h
  exact congrArg Prod.fst (Sum.inl.inj h)

theorem nestedLevel (r : Nat) (hr : r ≤ ws.length+1) (hk : k>0) (D : Block k ws) (hn : n = need k (r::ws))
    {W : Type} (F : W → W → Prop) (e : Level n D → W) (he : Inj e)
    (inside : ∀ x y, F (e x) (e y) → Edge n hk D x y)
    (ext : External F e (port n hk D)) :
    Tower F k (r::ws) (Image e) := by
  let q := fun i => e (port n hk D i)
  have hq : Inj q := by intro i j h; exact portInj n hk D (he h)
  obtain ⟨a,entrance⟩ := ext
  rw [Tower]
  refine ⟨(fins n).map q,a,ndMap q hq _ (finsND _),?_,?_,?_,?_,?_⟩
  · rw [List.length_map,finsLen,hn]
    exact Nat.le_refl _
  · intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact ⟨_,rfl⟩
  · intro u v edge no yes
    obtain ⟨⟨i,hi⟩,eq⟩ := entrance u v edge no yes
    exact ⟨List.mem_map.mpr ⟨i,inFins _,hi⟩,eq⟩
  · intro p hp v hv d ld walk
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    by_cases eq : i=j
    · rw [eq]
    let f := fun x : Fin n => if x=i then r else 0
    have bd : ∀ x, f x ≤ ws.length+1 := by intro x; dsimp [f]; split <;> omega
    obtain ⟨g,lipg,matchg⟩ := pot hk D f bd
    have bad := separate he inside g lipg (port n hk D i) d (q j) walk
      (port n hk D j) rfl
    rw [matchg,matchg] at bad
    simp [f,Ne.symm eq] at bad
    omega
  intro Q nd sub len
  obtain ⟨sel,selIn⟩ := chooseSel nd sub len
  let emb := fun x => e (child D sel x)
  have hinj : Inj emb := by intro x y h; exact childInj D sel (he h)
  have inner : ∀ x y, F (emb x) (emb y) → D.E x y := by
    intro x y h
    exact (inside (child D sel x) (child D sel y) h).2
  have cut : ∀ u v, F u v → ¬Image emb u → Image emb v →
      ∃ i, emb (D.port i)=v ∧ u=q (sel.val i) := by
    rintro u v edge no ⟨y,rfl⟩
    by_cases old : Image e u
    · obtain ⟨x,rfl⟩ := old
      have h := inside x (child D sel y) edge
      rcases x with z|⟨f,x⟩
      · obtain ⟨i,hz,hy⟩ := h
        subst z; subst y
        exact ⟨i,rfl,rfl⟩
      · change f=sel ∧ D.E x y at h
        obtain ⟨rfl,_⟩ := h
        exact False.elim (no ⟨x,rfl⟩)
    · obtain ⟨⟨i,hi⟩,_⟩ := entrance u (emb y) edge old ⟨_,rfl⟩
      have impossible : port n hk D i = child D sel y := he hi
      cases impossible
  have ok : ws≠[] → External F emb D.port := fun ne =>
    makeExternal hinj (D.distinct ne) _ cut
  refine ⟨Image emb,?_,?_,D.nested F emb hinj inner ok⟩
  · rintro u ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · intro u v edge no yes
    obtain ⟨i,_,rfl⟩ := cut u v edge no yes
    exact selIn i


def Fit : List Nat → Prop
  | [] => True
  | r :: ws => r ≤ ws.length+1 ∧ Fit ws

theorem enough (k : Nat) (l : List Nat) (hk : 0<k) : k ≤ need k l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons r ws ih =>
    rw [need]
    have hp : 1≤k^r := Nat.pow_pos hk
    have h := Nat.mul_le_mul_left (need k ws-1) hp
    rw [Nat.mul_one] at h
    omega

theorem blocks (k : Nat) (l : List Nat) (hk : 0<k) (fit : Fit l) :
    Nonempty (Block k l) := by
  induction l with
  | nil => exact baseBlock k
  | cons r ws ih =>
    rw [Fit] at fit
    obtain ⟨D⟩ := ih fit.2
    let n := need k (r::ws)
    have kn : k≤n := enough k (r::ws) hk
    refine ⟨⟨Level n D,?_,Edge n hk D,sym hk D,port n hk D,fun _ => portInj _ _ _,
      pot hk D,levelFan hk kn D,?_⟩⟩
    · exact smSum (smProd (smFin _) (smProd (smFin _) (smFin _)))
        (smProd (smSub (smFun (smFin _) _) Inj) D.finite)
    · intro W F e he inn ext
      exact nestedLevel r fit.1 hk D rfl F e he inn (ext (by simp))
