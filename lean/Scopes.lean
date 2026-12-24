/-
An edge is indexed by a member of R. F gives the full family of its
descendant labels. Equal sets represent successive edges on a chain.
-/
import Base
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

def Lam (R : S α) (F : α → S α) :=
  ∀ ⦃i⦄, i ∈ R → ∀ ⦃j⦄, j ∈ R → Hit (F i) (F j) → F i ⊆ F j ∨ F j ⊆ F i

def below (R : S α) (F : α → S α) (X : S α) : S α :=
  fun i => i ∈ R ∧ F i ⊆ X
def above (R : S α) (F : α → S α) (X : S α) : S α :=
  fun i => i ∈ R ∧ X ⊆ F i
def paths (R : S α) (F : α → S α) (X : S α) : S α :=
  fun i => i ∈ R ∧ Hit X (F i)
def loss (M : Mat α) (E X : S α) := M E - M (E \ X)
def Share (M : Mat α) (E R : S α) (F : α → S α) :=
  ∀ X, n (below R F X) ≤ loss M E X
def Short (E R : S α) (F : α → S α) (t : Int) :=
  0 ≤ t ∧ ∀ ⦃x⦄, x ∈ E → n (above R F {x}) ≤ t

structure Valid (M : Mat α) (E R : S α) (F : α → S α) : Prop where
  lam : Lam R F
  size : n R = M E
  share : Share M E R F

def HasTree (M : Mat α) (E : S α) (t : Int) :=
  ∃ R F, Valid M E R F ∧ Short E R F t

omit [Ground α] in
@[simp] theorem mem_below : i ∈ below R F X ↔ i ∈ R ∧ F i ⊆ X := Iff.rfl
omit [Ground α] in
@[simp] theorem mem_above : i ∈ above R F X ↔ i ∈ R ∧ X ⊆ F i := Iff.rfl
omit [Ground α] in
@[simp] theorem mem_paths : i ∈ paths R F X ↔ i ∈ R ∧ Hit X (F i) := Iff.rfl

macro "scopes" : tactic => `(tactic|
  (simp only [Ne, s_ext, sub_iff, dj_iff, hit_iff, mem_un, mem_in,
    mem_sd, mem_one, mem_nil, mem_all, mem_below, mem_above, mem_paths] at * <;>
   grind only))

theorem loss_nn (M : Mat α) (E X : S α) : 0 ≤ loss M E X := by
  unfold loss
  have := M.mono (sub_sd E X)
  omega

theorem loss_mono (M : Mat α) (E : S α) (s : X ⊆ Y) :
    loss M E X ≤ loss M E Y := by
  unfold loss
  have := M.mono (show E \ Y ⊆ E \ X by sets)
  omega

theorem loss_add (M : Mat α) (E : S α) (dj : Disj X Y) :
    loss M E X + loss M E Y ≤ loss M E (X ∪ Y) := by
  have v := M.sm (E \ X) (E \ Y)
  rw [show (E \ X) ∪ (E \ Y) = E by sets,
      show (E \ X) ∩ (E \ Y) = E \ (X ∪ Y) by sets] at v
  unfold loss
  omega

omit [Ground α] in
theorem below_sub (s : P ⊆ R) (F : α → S α) (X : S α) :
    below P F X ⊆ below R F X := fun _ a => ⟨s a.1, a.2⟩

omit [Ground α] in
theorem above_sub (s : P ⊆ R) (F : α → S α) (X : S α) :
    above P F X ⊆ above R F X := fun _ a => ⟨s a.1, a.2⟩

omit [Ground α] in
theorem Lam.sub (l : Lam R F) (s : P ⊆ R) : Lam P F :=
  fun _ i _ j => l (s i) (s j)

theorem Short.sub (sh : Short E R F t) (a : X ⊆ E) (b : P ⊆ R) : Short X P F t :=
  ⟨sh.1, fun x m => Int.le_trans (n_mono (above_sub b F {x})) (sh.2 (a m))⟩

theorem Short.mono (sh : Short E R F t) (le : t ≤ d) : Short E R F d :=
  ⟨Int.le_trans sh.1 le, fun _ m => Int.le_trans (sh.2 m) le⟩

theorem HasTree.mono (tr : HasTree M E t) (le : t ≤ d) : HasTree M E d := by
  obtain ⟨R,F,va,sh⟩ := tr
  exact ⟨R,F,va,sh.mono le⟩

theorem Share.edge_hits (sh : Share M E R F) (a : i ∈ R) : Hit E (F i) := by
  apply Classical.byContradiction
  intro no
  have m : i ∈ below R F (F i) := ⟨a, sub_refl _⟩
  have := n_pos (nonempty_of m)
  have p := sh (F i)
  unfold loss at p
  rw [show E \ F i = E by sets] at p
  omega

theorem Share.count (sh : Share M E R F) : n R ≤ M E := by
  have eq : below R F AllSet = R := by scopes
  have p := sh AllSet
  unfold loss at p
  rw [eq, show E \ AllSet = ∅ by sets, M.zero] at p
  omega

theorem Valid.cover (va : Valid M E R F) (s : Y ⊆ E) : M Y ≤ n (paths R F Y) := by
  have eq : below R F (E \ Y ∪ (AllSet \ E)) = R \ paths R F Y := by scopes
  have b := va.share (E \ Y ∪ (AllSet \ E))
  have a : paths R F Y ⊆ R := fun _ u => u.1
  unfold loss at b
  rw [eq, show E \ (E \ Y ∪ (AllSet \ E)) = Y by sets, n_sd a, va.size] at b
  omega

theorem share_of_cover (count : n R = M E)
    (cov : ∀ Y, Y ⊆ E → M Y ≤ n (paths R F Y)) : Share M E R F := by
  intro X
  have p := cov (E \ X) (sub_sd _ _)
  have a : paths R F (E \ X) ⊆ R := fun _ u => u.1
  have e : below R F X ⊆ R \ paths R F (E \ X) := by scopes
  have b := n_mono e
  rw [n_sd a, count] at b
  unfold loss
  omega

theorem Valid.eqOn (va : Valid M E R F) (q : EqOn M N E) : Valid N E R F := by
  refine ⟨va.lam, va.size.trans (q (sub_refl _)), ?_⟩
  intro X
  have p := va.share X
  unfold loss at *
  rwa [q (sub_refl _), q (sub_sd E X)] at p

theorem maximal_row (F : α → S α) (ne : R ≠ ∅) :
    ∃ v, v ∈ R ∧ ∀ i, i ∈ R → F v ⊆ F i → F i ⊆ F v := by
  obtain ⟨x,hx⟩ := nonempty.mp ne
  obtain ⟨v,hv,p⟩ := maximize R (fun i => n (F i)) (n AllSet)
    (fun _ _ => n_mono (sub_all _)) x hx
  exact ⟨v,hv,fun i hi s => (eq_of_card s (p i hi)) ▸ sub_refl _⟩

theorem share_insert (l : Lam R F) (a : v ∈ R)
    (b : ∀ i, i ∈ R → F v ⊆ F i → F i ⊆ F v)
    (s : P ⊆ R \ {v}) (sh : Share M E P F)
    (slack : n (below P F (F v)) < loss M E (F v)) :
    Share M E (P ∪ {v}) F := by
  intro X
  by_cases u : F v ⊆ X
  · have incl : below (P ∪ {v}) F X ⊆
        (below P F (F v) ∪ {v}) ∪ below P F (X \ F v) := by
      intro i hi
      rcases mem_below.mp hi with ⟨ip,ix⟩
      rcases mem_un.mp ip with ip|ep
      · by_cases h : Hit (F i) (F v)
        · have key : F i ⊆ F v := (l (s ip).1 a h).elim id (b i (s ip).1)
          exact Or.inl (Or.inl ⟨ip,key⟩)
        · exact Or.inr ⟨ip,by sets⟩
      · exact Or.inl (Or.inr ep)
    have c1 := n_mono incl
    have c2 := n_un (below P F (F v) ∪ {v}) (below P F (X \ F v))
    have c3 := n_un (below P F (F v)) {v}
    rw [n_one] at c3
    have c4 := sh (X \ F v)
    have c5 := loss_add M E (sd_disj X (F v)).sym
    rw [split_un' u] at c5
    omega
  · have eq : below (P ∪ {v}) F X = below P F X := by scopes
    rw [eq]
    exact sh X

theorem share_of_tests {R : S α} (l : Lam R F)
    (test : ∀ i, i ∈ R → n (below R F (F i)) ≤ loss M E (F i)) :
    Share M E R F := by
  by_cases ne : R = ∅
  · intro X
    have eq : below R F X = ∅ := by scopes
    rw [eq, n_zero]
    exact loss_nn _ _ _
  obtain ⟨v,a,b⟩ := maximal_row F ne
  have recu : Share M E (R \ {v}) F := share_of_tests (l.sub (sub_sd R {v}))
    (fun i m => Int.le_trans (n_mono (below_sub (sub_sd _ _) F _)) (test i m.1))
  have key := test v a
  have av : v ∈ below R F (F v) := ⟨a,sub_refl _⟩
  have eq : below (R \ {v}) F (F v) = below R F (F v) \ {v} := by scopes
  have y := share_insert l a b (sub_refl _) recu (by rw [eq,n_erase av]; omega)
  rwa [split_one a] at y
termination_by (n R).toNat
decreasing_by have := n_erase a; have := n_nonneg (R \ {v}); omega

end Depth.Oracle
