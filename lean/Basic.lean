import Base
set_option autoImplicit false
namespace Depth
variable {α : Type} [Ground α]
variable {M N L : Mat α} {i j : α} {k m : Int} {x y z t p q u v : S α}

theorem con_loss (M : Mat α) (z : S α) (s : x ⊆ y) :
    M x - (M ／ z) x ≤ M y - (M ／ z) y := by
  have p := con_anti M s z
  rw [con_r, con_r] at p
  rw [con_r, con_r, un_comm z x, un_comm z y]
  omega

theorem Indep.empty (M : Mat α) : Indep M ∅ := by simp [Indep, M.zero]
theorem Indep.augment (h : Indep M x) (a : M x < M (x ∪ {i})) :
    Indep M (x ∪ {i}) := by
  have := M.card (x ∪ {i})
  have := n_un x {i}
  rw [n_one] at this
  unfold Indep at *
  omega

theorem Indep.pair (a : Indep M x) (d : Disj x y) :
    Indep (M ／ x) y ↔ Indep M (x ∪ y) := by
  unfold Indep at *
  rw [con_r, d.add]
  omega

theorem Indep.skew (h : Indep (M ／ x) y) : Skew M x y := by
  rw [skew_iff]
  exact Eq.trans h h.of_con.symm

theorem Indep.disj (h : Indep (M ／ x) y) : Disj x y := by
  intro i a b
  have r := h.sub (one_sub b)
  unfold Indep at r
  rw [n_one, con_r, un_of_sub' (one_sub a)] at r
  omega

theorem Indep.transfer (h : Indep M x) (e : EqOn M N x) : Indep N x :=
  (e (sub_refl _)).symm.trans h

theorem Circ.dep (c : Circ M x) : ¬Indep M x := by
  have := c.1
  unfold Indep
  omega
theorem Circ.ne (c : Circ M x) : x ≠ ∅ := by
  intro e
  subst x
  exact c.dep (Indep.empty M)
theorem Circ.pos (c : Circ M x) : 1 ≤ n x := n_pos c.ne
theorem Circ.proper (c : Circ M x) (s : y ⊆ x) (h : y ≠ x) : Indep M y := by
  obtain ⟨i, ix, iy⟩ := not_sub (show ¬x ⊆ y from fun a => h (sub_anti s a))
  exact (c.2 ix).sub (by sets)
theorem Circ.unique (a : Circ M x) (b : Circ M y) (h : x ⊆ y) : x = y :=
  Classical.byContradiction fun ne => a.dep (b.proper h ne)

theorem Circ.transfer (h : Circ M x) (e : EqOn M N x) : Circ N x := by
  refine ⟨?_, fun i hi => (h.2 hi).transfer (e.sub (sub_sd _ _))⟩
  rw [← e (sub_refl _)]
  exact h.1


theorem exists_circ (h : ¬Indep M x) : ∃ q, q ⊆ x ∧ Circ M q := by
  obtain ⟨q, ⟨s, d⟩, small⟩ := small_set (fun q => q ⊆ x ∧ ¬Indep M q) x ⟨sub_refl _, h⟩
  have a : ∀ ⦃i⦄, i ∈ q → Indep M (q \ {i}) := by
    intro i hi
    apply Classical.byContradiction
    intro neg
    have e := small _ (sub_sd q {i}) ⟨sub_trans (sub_sd _ _) s, neg⟩
    have q' : i ∈ q \ {i} := by rw [e]; exact hi
    exact q'.2 rfl
  refine ⟨q, s, ?_, a⟩
  have ne : q ≠ ∅ := by intro e; subst q; exact d (Indep.empty _)
  obtain ⟨i, hi⟩ := nonempty.mp ne
  have := M.mono (sub_sd q {i})
  have := M.card q
  have ai := a hi
  unfold Indep at d ai
  rw [n_erase hi] at ai
  omega

theorem Circ.two (a : Circ M x) (b : Circ M y) (ne : x ≠ y) :
    M (x ∪ y) + 2 ≤ n (x ∪ y) := by
  have h := a.proper (show x ∩ y ⊆ x by sets)
    (show x ∩ y ≠ x from fun e => ne (a.unique b (by sets)))
  have := M.sm x y
  have := n_add x y
  have := a.1
  have := b.1
  unfold Indep at h
  omega

theorem Circ.single_null (a : Circ M x) (b : Circ M y) (sx : x ⊆ z)
    (sy : y ⊆ z) (r : n z ≤ M z + 1) : x = y := by
  apply Classical.byContradiction
  intro ne
  have := a.two b ne
  have := M.growth (un_sub sx sy)
  omega

def Basis (M : Mat α) (x b : S α) := b ⊆ x ∧ Indep M b ∧ M b = M x

theorem Basis.con (a : Basis M x y) : M ／ y = M ／ x := con_span a.1 a.2.2
theorem Basis.size (a : Basis M x y) : n y = M x :=
  Eq.trans (Eq.symm a.2.1) a.2.2

theorem extends_basis (s : y ⊆ x) (a : Indep M y) : ∃ b, y ⊆ b ∧ Basis M x b := by
  obtain ⟨b, ⟨u', v', h⟩, large⟩ :=
    large_set (fun b => y ⊆ b ∧ b ⊆ x ∧ Indep M b) y ⟨sub_refl _, s, a⟩
  have one : ∀ i, i ∈ x → M (b ∪ {i}) = M b := by
    intro i hi
    have w := M.mono (sub_left b {i})
    apply Int.le_antisymm _ w
    apply Int.le_of_not_gt
    intro g
    have ai := h.augment g
    have := large _ ⟨sub_trans u' (sub_left _ _), un_sub v' (one_sub hi), ai⟩
    unfold Indep at ai h
    omega
  have span : ∀ t, b ⊆ t → t ⊆ x → M t = M b := by
    intro t bt tx
    induction t using WellFounded.induction (measure (fun (z : S α) => (n z).toNat)).wf with
    | h t ih =>
      by_cases tb : t ⊆ b
      · rw [sub_anti tb bt]
      obtain ⟨i, ti, ib⟩ := not_sub tb
      have bp : b ⊆ t \ {i} := by sets
      have e := M.span_mono bp (one i (tx ti))
      rw [split_one ti] at e
      refine e.trans (ih (t \ {i}) ?_ bp (sub_trans (sub_sd _ _) tx))
      change (n (t \ {i})).toNat < (n t).toNat
      have := n_pos (nonempty_of ti)
      rw [n_erase ti]
      omega
  exact ⟨b, u', v', h, (span x v' (sub_refl _)).symm⟩

theorem basis (M : Mat α) (x : S α) : ∃ b, Basis M x b := by
  obtain ⟨b, _, h⟩ := extends_basis (empty_sub x) (Indep.empty M)
  exact ⟨b, h⟩


theorem Circ.basis (c : Circ M x) (a : i ∈ x) : Basis M x (x \ {i}) := by
  refine ⟨sub_sd _ _, c.2 a, ?_⟩
  have e := c.2 a
  unfold Indep at e
  rw [n_erase a] at e
  have := c.1
  omega

theorem Circ.span (c : Circ M x) (a : i ∈ x) : M (x \ {i}) = M x :=
  (c.basis a).2.2

theorem Circ.contract (c : Circ M x) (s : y ⊆ x) (ne : y ≠ x) :
    Circ (M ／ y) (x \ y) := by
  have h := c.proper s ne
  constructor
  · have := c.1
    unfold Indep at h
    rw [con_r, split_un' s, n_sd s]
    omega
  · intro i a
    rw [Indep.pair h (by sets), show y ∪ ((x \ y) \ {i}) = x \ {i} by sets]
    exact c.2 a.1

theorem Circ.inactive (c : Circ (M ／ x) y) (h : ¬Indep M y) : Circ M y := by
  have a := con_le M x y
  have b := M.card y
  have := c.1
  unfold Indep at h
  exact ⟨by omega, fun _ hi => (c.2 hi).of_con⟩
theorem Circ.skew (c : Circ (M ／ x) y) (h : Circ M y) : Skew M x y := by
  have := c.1
  have := h.1
  rw [skew_iff]
  omega

theorem dep_of_con (h : ¬Indep M y) (x : S α) : ¬Indep (M ／ x) y :=
  fun a => h a.of_con
theorem Indep.less (h : Indep (M ／ x) y) (s : z ⊆ x) : Indep (M ／ z) y := by
  have := con_anti M s y
  have := (M ／ z).card y
  unfold Indep at *
  omega

theorem active_iff : Active M x y ↔ (M ／ y) x < M x := by
  constructor
  · rintro ⟨q, s, c, a⟩
    have := con_loss M y s
    have := c.1
    unfold Indep at a
    omega
  · intro g
    obtain ⟨b, h⟩ := basis M x
    have nd : ¬Indep (M ／ y) b := by
      have := (M ／ y).mono h.1
      have := h.size
      unfold Indep
      omega
    obtain ⟨q, s, c⟩ := exists_circ nd
    exact ⟨q, sub_trans s h.1, c, h.2.1.sub s⟩

theorem no_active (a : ¬Active M x y) : EqOn (M ／ y) M x := by
  rw [active_iff] at a
  exact (skew_iff.mpr (Int.le_antisymm (con_le M y x) (Int.le_of_not_gt a))).eqOn

theorem Active.sub (h : Active M x y) (s : x ⊆ z) : Active M z y := by
  obtain ⟨q, u', c, a⟩ := h
  exact ⟨q, sub_trans u' s, c, a⟩

theorem Active.con (h : Active M x y) (a : Skew M y t) :
    Active (M ／ t) (x \ t) y := by
  rw [active_iff] at h ⊢
  rw [con_comm, con_r, con_r M t, skew_iff.mp a, show t ∪ (x \ t) = t ∪ x by sets]
  have := con_loss M y (sub_right t x)
  omega


theorem Longest.le (h : Longest M x y) (s : z ⊆ x) (c : Circ M z) :
    n z ≤ n y := h.2.2 s c
theorem exists_longest (h : ¬Indep M x) : ∃ q, Longest M x q := by
  obtain ⟨q, a, c⟩ := exists_circ h
  obtain ⟨d, v', w⟩ := large_set (fun d => d ⊆ x ∧ Circ M d) q ⟨a, c⟩
  exact ⟨d, v'.1, v'.2, fun _ s g => w _ ⟨s, g⟩⟩
theorem Cap.sub (h : Cap M x k) (s : y ⊆ x) : Cap M y k :=
  fun _ a => h (sub_trans a s)
theorem Cap.mono (h : Cap M x k) (s : k ≤ m) : Cap M x m :=
  fun _ a c => Int.le_trans (h a c) s
theorem Cap.transfer (h : Cap M x k) (e : EqOn M N x) : Cap N x k :=
  fun _ a c => h a (c.transfer (e.symm.sub a))

end Depth
