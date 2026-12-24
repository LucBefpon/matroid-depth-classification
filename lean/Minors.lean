/-
Releasing a contraction costs at most one level. This also controls
the actual depth of a minor-minimal obstruction.
-/
import Size
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {H : Nat}

theorem tree_zero (eq : M E = 0) : HasTree M E 0 := by
  refine ⟨∅,fun _ => ∅,⟨fun _ m => False.elim (mem_nil m),?_,share_empty _ _ _⟩,
    Int.le_refl _,?_⟩
  · rw [n_zero,eq]
  · intro x _
    rw [show above (∅ : S α) (fun _ => ∅) {x} = ∅ by scopes,n_zero]
    omega

theorem HasTree.eqOn (tr : HasTree M E t) (g : EqOn M N E) : HasTree N E t := by
  obtain ⟨R,F,v,s⟩ := tr
  exact ⟨R,F,v.eqOn g,s⟩

open Classical in
noncomputable def top (F : α → S α) (E : S α) (i j : α) :=
  if j = i then E else F j

theorem release_nonloop (m : i ∈ E) (p : M {i} = 1)
    (tr : HasTree (M ／ {i}) (E \ {i}) t) : HasTree M E (t+1) := by
  obtain ⟨R,F,rows,va,sh,scope⟩ := tr.normal
  have dj : Disj R {i} := by sets
  have diff : ∀ j, j ∈ R → top F E i j = F j := by
    intro j h
    have q : j ≠ i := (rows h).2
    simp [top,q]
  have eq : n (R ∪ {i}) = M E := by
    rw [dj.add,n_one,va.size,con_r,split_un' (one_sub m),p]; omega
  refine ⟨R ∪ {i},top F E i,⟨?_,eq,share_of_cover eq ?_⟩,
    by have := sh.1; omega,?_⟩
  · intro j hj k hk
    rcases mem_un.mp hj with a|a <;> rcases mem_un.mp hk with b|b
    · rw [diff j a,diff k b]
      exact va.lam a b
    · have s : F j ⊆ E \ {i} := by
        -- Normalization also confines every old row to the old labels.
        exact scope j a
      rw [diff j a,mem_one.mp b]
      simp only [top,ite_true]
      exact fun _ => Or.inl (sub_trans s (sub_sd _ _))
    · rw [diff k b,mem_one.mp a]
      simp only [top,ite_true]
      exact fun _ => Or.inr (sub_trans (scope k b) (sub_sd _ _))
    · rw [mem_one.mp a,mem_one.mp b]
      exact fun _ => Or.inl (sub_refl _)
  · intro Y sub
    by_cases ne : Y = ∅
    · rw [ne,M.zero]; exact n_nonneg _
    have a := va.cover (show Y \ {i} ⊆ E \ {i} by sets)
    rw [con_r,p,show {i} ∪ (Y \ {i}) = Y ∪ {i} by sets] at a
    have lower := M.mono (sub_left Y {i})
    have b : paths R F (Y \ {i}) ∪ {i} ⊆ paths (R ∪ {i}) (top F E i) Y := by
      intro j h
      rcases mem_un.mp h with c|c
      · obtain ⟨q,x,g,y⟩ := mem_paths.mp c
        exact ⟨Or.inl q,x,g.1,by rwa [diff j q]⟩
      · obtain ⟨x,q⟩ := nonempty.mp ne
        refine ⟨Or.inr c,x,q,?_⟩
        rw [mem_one.mp c]; simpa [top] using sub q
    have g := n_mono b
    rw [(dj.shrink (show paths R F (Y \ {i}) ⊆ R from fun _ m => m.1)
      (sub_refl _)).add,n_one] at g
    omega
  · intro x a
    have inc : above (R ∪ {i}) (top F E i) {x} ⊆ above R F {x} ∪ {i} := by
      intro j h
      obtain ⟨m,s⟩ := mem_above.mp h
      rcases mem_un.mp m with q|q
      · rw [diff j q] at s
        exact Or.inl ⟨q,s⟩
      · exact Or.inr q
    have count := n_mono inc
    have lim := n_un (above R F {x}) {i}
    rw [n_one] at lim
    have depth : n (above R F {x}) ≤ t := by
      by_cases e : x = i
      · have eq : above R F {x} = ∅ := by scopes
        rw [eq,n_zero]; exact sh.1
      · exact sh.2 ⟨a,e⟩
    omega

theorem HasTree.rank (M : Mat α) (E : S α) : HasTree M E (M E) := by
  by_cases z : M E = 0
  · rw [z]; exact tree_zero z
  have some : ∃ i, i ∈ E ∧ M {i} = 1 := by
    obtain ⟨B,s,b,c⟩ := basis M E
    have ne : B ≠ ∅ := by intro e; rw [e,M.zero] at c; omega
    obtain ⟨i,m⟩ := nonempty.mp ne
    have h := b.sub (one_sub m)
    unfold Indep at h; rw [n_one] at h
    exact ⟨i,s m,h⟩
  obtain ⟨i,m,a⟩ := some
  have g := HasTree.rank (M ／ {i}) (E \ {i})
  have eq : (M ／ {i}) (E \ {i}) + 1 = M E := by rw [con_r,split_un' (one_sub m),a]; omega
  have tr := release_nonloop m a g
  rwa [eq] at tr
termination_by (n E).toNat
decreasing_by have := n_erase m; have := n_nonneg (E \ {i}); omega

def MinimalMinor (M : Mat α) (E : S α) (H : Nat) :=
  ¬HasTree M E H ∧
    ∀ i, i ∈ E → HasTree M (E \ {i}) H ∧ HasTree (M ／ {i}) (E \ {i}) H

theorem obstruction (bad : MinimalMinor M E H) :
    Exact M E ((H+1 : Nat) : Int) ∧ n E ≤ sizeBound (H+1) := by
  have nz : M E ≠ 0 := by
    intro z
    exact bad.1 ((tree_zero z).mono (by omega))
  obtain ⟨B,s,b,c⟩ := basis M E
  have ne : B ≠ ∅ := by intro e; rw [e,M.zero] at c; omega
  obtain ⟨i,m⟩ := nonempty.mp ne
  have h := b.sub (one_sub m)
  unfold Indep at h
  rw [n_one] at h
  have depth : Exact M E ((H+1 : Nat) : Int) := by
    refine ⟨(release_nonloop (s m) h (bad.2 i (s m)).2).mono (by omega),?_⟩
    intro t tr
    have no : ¬t ≤ (H : Int) := fun le => bad.1 (tr.mono le)
    omega
  have crit : Critical M E (H+1) := by
    refine ⟨depth,?_⟩
    intro X a w
    obtain ⟨j,p,q⟩ := not_sub (show ¬ E ⊆ X from fun r => w (sub_anti a r))
    exact ⟨H,by omega, (bad.2 j p).1.restrict (by sets)⟩
  exact ⟨depth,crit.size⟩

end Depth.Oracle
