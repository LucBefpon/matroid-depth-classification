/-
A sufficient condition for a single attachment. The old scopes which
must contain the new component lie on one short path.
-/
import Reserve
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

def Need (M : Mat α) (D C R : S α) (F : α → S α) : S α :=
  fun i => i ∈ R ∧ (M ／ D) C < (M ／ (D \ F i)) C

theorem need_up (a : i ∈ Need M D C R F) (m : j ∈ R) (s : F i ⊆ F j) :
    j ∈ Need M D C R F :=
  ⟨m,Int.lt_of_lt_of_le a.2 (con_anti M (show D \ F j ⊆ D \ F i by sets) C)⟩

def grow (F : α → S α) (P C : S α) (i : α) : S α :=
  fun x => x ∈ F i ∨ (i ∈ P ∧ x ∈ C)

open Classical in
noncomputable def graft (R P C : S α) (F G : α → S α) (i : α) :=
  if i ∈ R then grow F P C i else G i

omit [Ground α] in
theorem mem_grow : x ∈ grow F P C i ↔ x ∈ F i ∨ (i ∈ P ∧ x ∈ C) := Iff.rfl

omit [Ground α] in
theorem graft_left (a : i ∈ R) (P C : S α) (F G : α → S α) :
    graft R P C F G i = grow F P C i := by simp [graft,a]

omit [Ground α] in
theorem graft_right (a : i ∉ R) (P C : S α) (F G : α → S α) :
    graft R P C F G i = G i := by simp [graft,a]

macro "growth" : tactic => `(tactic|
  (simp only [Ne, s_ext, sub_iff, dj_iff, hit_iff, mem_un, mem_in,
    mem_sd, mem_one, mem_nil, mem_all, mem_below, mem_above, mem_paths,
    mem_grow] at * <;> grind only))

omit [Ground α] in
theorem graft_lam (dj : Disj D C) (rows : Disj R U)
    (fa : ∀ i, i ∈ R → F i ⊆ D) (ga : ∀ i, i ∈ U → G i ⊆ C)
    (fl : Lam R F) (gl : Lam U G)
    (up : ∀ i, i ∈ P → ∀ j, j ∈ R → F i ⊆ F j → j ∈ P)
    (chain : ∀ i, i ∈ P → ∀ j, j ∈ P → F i ⊆ F j ∨ F j ⊆ F i) :
    Lam (R ∪ U) (graft R P C F G) := by
  intro i mi j mj
  rcases mem_un.mp mi with hi|hi <;> rcases mem_un.mp mj with hj|hj
  · rw [graft_left hi,graft_left hj]
    intro hit
    have ai := fa i hi
    have aj := fa j hj
    have cmp : F i ⊆ F j ∨ F j ⊆ F i := by
      by_cases p : Hit (F i) (F j)
      · exact fl hi hj p
      · exact chain i (by growth) j (by growth)
    rcases cmp with s|s
    · have p := fun a => up i a j hj s
      left; growth
    · have p := fun a => up j a i hi s
      right; growth
  · rw [graft_left hi,graft_right (fun a => rows a hj)]
    have s := fa i hi; have q := ga j hj
    intro; right; growth
  · rw [graft_right (fun a => rows a hi),graft_left hj]
    have s := ga i hi; have q := fa j hj
    intro; left; growth
  · rw [graft_right (fun a => rows a hi),graft_right (fun a => rows a hj)]
    exact gl hi hj

theorem graft_short (dj : Disj D C) (rows : Disj R U)
    (fa : ∀ i, i ∈ R → F i ⊆ D) (ga : ∀ i, i ∈ U → G i ⊆ C)
    (fs : Short D R F t) (gs : Short C U G h) (space : n P + h ≤ t) :
    Short (D ∪ C) (R ∪ U) (graft R P C F G) t := by
  refine ⟨fs.1,?_⟩
  intro x m
  rcases mem_un.mp m with d|c
  · apply Int.le_trans _ (fs.2 d)
    apply n_mono
    intro i hi
    obtain ⟨a,b⟩ := mem_above.mp hi
    rcases mem_un.mp a with a|a
    · rw [graft_left a] at b
      exact ⟨a,by growth⟩
    · rw [graft_right (fun v => rows v a)] at b
      exact False.elim (dj d (ga i a (b (mem_one.mpr rfl))))
  · have s : above (R ∪ U) (graft R P C F G) {x} ⊆ P ∪ above U G {x} := by
      intro i hi
      obtain ⟨a,b⟩ := mem_above.mp hi
      rcases mem_un.mp a with a|a
      · rw [graft_left a] at b
        have f := fa i a
        exact Or.inl (show i ∈ P by growth)
      · rw [graft_right (fun v => rows v a)] at b
        exact Or.inr ⟨a,b⟩
    have aux := n_mono s
    have := n_un P (above U G {x})
    have := gs.2 c
    omega

theorem graft_private (dj : Disj D C) (rows : Disj R U)
    (va : Valid M D R F) (ga : ∀ i, i ∈ U → G i ⊆ C)
    (pr : Valid (M ／ D) C U G) (i : α) (hi : i ∈ U) (P : S α) :
    n (below (R ∪ U) (graft R P C F G) (graft R P C F G i)) ≤
      loss M (D ∪ C) (graft R P C F G i) := by
  rw [graft_right (fun a => rows a hi)]
  have inc : below (R ∪ U) (graft R P C F G) (G i) ⊆ below U G (G i) := by
    intro j hj
    obtain ⟨m,s⟩ := mem_below.mp hj
    rcases mem_un.mp m with a|a
    · rw [graft_left a] at s
      obtain ⟨x,d,f⟩ := va.share.edge_hits a
      exact False.elim (dj d (ga i hi (s (Or.inl f))))
    · rw [graft_right (fun q => rows q a)] at s
      exact ⟨a,s⟩
  have p := pr.share (G i)
  have q := ga i hi
  have e : (D ∪ C) \ G i = D ∪ (C \ G i) := by sets
  apply Int.le_trans (n_mono inc)
  unfold loss at *
  rw [con_r,con_r] at p
  rw [e]
  omega

theorem graft_old (dj : Disj D C) (rows : Disj R U)
    (va : Valid M D R F) (fa : ∀ i, i ∈ R → F i ⊆ D)
    (pr : Valid (M ／ D) C U G) (i : α) (hi : i ∈ R)
    (enough : Need M D C R F ⊆ P) :
    n (below (R ∪ U) (graft R P C F G) (graft R P C F G i)) ≤
      loss M (D ∪ C) (graft R P C F G i) := by
  rw [graft_left hi]
  have a := fa i hi
  have p := va.share (F i)
  have b := pr.size
  rw [con_r] at b
  have reduce : ∀ j, j ∈ R → grow F P C j ⊆ grow F P C i → F j ⊆ F i := by
    intro j m s
    have := fa j m
    growth
  by_cases req : i ∈ P
  · have inc : below (R ∪ U) (graft R P C F G) (grow F P C i) ⊆
        below R F (F i) ∪ U := by
      intro j hj
      obtain ⟨m,s⟩ := mem_below.mp hj
      rcases mem_un.mp m with m|m
      · rw [graft_left m] at s
        exact Or.inl ⟨m,reduce j m s⟩
      · exact Or.inr m
    have e : (D ∪ C) \ grow F P C i = D \ F i := by growth
    have w := n_mono inc
    have := n_un (below R F (F i)) U
    unfold loss at *
    rw [e]
    omega
  · have inc : below (R ∪ U) (graft R P C F G) (grow F P C i) ⊆ below R F (F i) := by
      intro j hj
      obtain ⟨m,s⟩ := mem_below.mp hj
      rcases mem_un.mp m with m|m
      · rw [graft_left m] at s
        exact ⟨m,reduce j m s⟩
      · rw [graft_right (fun a => rows a m)] at s
        have := pr.share.edge_hits m
        growth
    have k : (M ／ (D \ F i)) C ≤ (M ／ D) C :=
      Int.le_of_not_gt (fun p => req (enough (show i ∈ Need M D C R F from ⟨hi,p⟩)))
    rw [con_r,con_r] at k
    have eq : (D ∪ C) \ grow F P C i = (D \ F i) ∪ C := by growth
    have w := n_mono inc
    unfold loss at *
    rw [eq]
    omega


/-- A normalized witness, with distinct row names from the label set.
Names are available because the rank is bounded by the number of labels. -/
structure Layout (M : Mat α) (D R : S α) (F : α → S α) (t : Int) : Prop where
  ids : R ⊆ D
  valid : Valid M D R F
  short : Short D R F t
  fit : ∀ i, i ∈ R → F i ⊆ D

/-- Retain every old edge, all incidences with old labels, and all
inclusions among old scopes. No new edge occurs on an old path. -/
structure Grows (D R : S α) (F : α → S α) (U : S α) (G : α → S α) : Prop where
  rows : R ⊆ U
  labels : ∀ i, i ∈ U → ∀ x, x ∈ D → (x ∈ G i ↔ i ∈ R ∧ x ∈ F i)
  order : ∀ i, i ∈ R → ∀ j, j ∈ R → F i ⊆ F j → G i ⊆ G j

structure Lifts (M : Mat α) (D E : S α) (t : Int) : Prop where
  inc : D ⊆ E
  run : ∀ R F, Layout M D R F t → ∃ U G, Layout M E U G t ∧ Grows D R F U G

theorem Lifts.id (M : Mat α) (E : S α) (t : Int) : Lifts M E E t :=
  ⟨sub_refl _,fun R F w => ⟨R,F,w,sub_refl _,
    fun _ m _ _ => ⟨fun p => ⟨m,p⟩,fun p => p.2⟩,fun _ _ _ _ p => p⟩⟩

theorem Lifts.trans (f : Lifts M D E t) (g : Lifts M E A t) : Lifts M D A t := by
  refine ⟨sub_trans f.inc g.inc,?_⟩
  intro R F va
  obtain ⟨U,G,b,m⟩ := f.run R F va
  obtain ⟨V,H,c,q⟩ := g.run U G b
  refine ⟨V,H,c,sub_trans m.rows q.rows,?_,?_⟩
  · intro i a x d
    rw [q.labels i a x (f.inc d)]
    constructor
    · rintro ⟨p,z⟩
      exact (m.labels i p x d).mp z
    · intro p
      exact ⟨m.rows p.1,(m.labels i (m.rows p.1) x d).mpr p⟩
  · intro i a j b s
    exact q.order i (m.rows a) j (m.rows b) (m.order i a j b s)

theorem Lifts.height (f : Lifts M D E t) (tree : HasTree M D t) : HasTree M E t := by
  obtain ⟨R,F,s,v,a,b⟩ := tree.normal
  obtain ⟨U,G,w,_⟩ := f.run R F ⟨s,v,a,b⟩
  exact ⟨U,G,w.valid,w.short⟩

theorem attach (dj : Disj D C) (s : R ⊆ D) (va : Valid M D R F)
    (sh : Short D R F t) (fa : ∀ i, i ∈ R → F i ⊆ D)
    (tr : HasTree (M ／ D) C h)
    (chain : ∀ i, i ∈ Need M D C R F → ∀ j, j ∈ Need M D C R F →
      F i ⊆ F j ∨ F j ⊆ F i)
    (space : n (Need M D C R F) + h ≤ t) :
    ∃ V H, Layout M (D ∪ C) V H t ∧ Grows D R F V H := by
  obtain ⟨U,G,f,pr,ps,ga⟩ := tr.normal
  let P := Need M D C R F
  have rows := dj.shrink s f
  have up : ∀ i, i ∈ P → ∀ j, j ∈ R → F i ⊆ F j → j ∈ P :=
    fun _ a _ b c => need_up a b c
  have lam := graft_lam dj rows fa ga va.lam pr.lam up chain
  refine ⟨R ∪ U,graft R P C F G,⟨by sets,⟨lam,?_,share_of_tests lam ?_⟩,
    graft_short dj rows fa ga sh ps space,?_⟩,sub_left _ _,?_,?_⟩
  · rw [rows.add,va.size,pr.size,con_r]; omega
  · intro i hi
    rcases mem_un.mp hi with a|a
    · exact graft_old dj rows va fa pr i a (sub_refl _)
    · exact graft_private dj rows va ga pr i a P

  · intro i m
    rcases mem_un.mp m with p|p
    · rw [graft_left p]
      have := fa i p
      growth
    · rw [graft_right (fun a => rows a p)]
      exact sub_trans (ga i p) (sub_right _ _)
  · intro i m x d
    rcases mem_un.mp m with p|p
    · rw [graft_left p]; growth
    · rw [graft_right (fun a => rows a p)]
      have := ga i p
      growth
  · intro i a j b le
    rw [graft_left a,graft_left b]
    have move := fun m => up i m j b le
    growth

end Depth.Oracle
