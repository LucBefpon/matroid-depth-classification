/-
Bounded restrictions and critical size. The general bound is
((H+1) 2^H)^(H+1).
-/
import Expose
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {D : α → S α} {H : Nat}

def branching (H : Nat) := (H : Int) + keepBudget H
def sizeBound (H : Nat) := (branching H)^(H+1)

theorem branching_eq (H : Nat) : branching H = ((H+1 : Nat) : Int) * (2 : Int)^H := by
  unfold branching keepBudget
  rw [binary_eq,Int.mul_sub,Int.mul_one]
  omega

theorem branching_pos (H : Nat) : 1 ≤ branching H := by
  cases H with
  | zero => decide
  | succ k => unfold branching; have := keep_nonneg (k+1); omega

theorem pow_pos (H k : Nat) : 1 ≤ (branching H)^k := by
  induction k with
  | zero => rw [Int.pow_zero]; omega
  | succ k ih =>
    have p := Int.mul_le_mul_of_nonneg_left (branching_pos H)
      (show 0 ≤ branching H^k by omega)
    rw [Int.mul_one] at p
    rw [Int.pow_succ]
    omega

theorem ancestor_bound (sh : Short E R F t) (s : X ⊆ E) (ne : X ≠ ∅) :
    n (above R F X) ≤ t := by
  obtain ⟨x,m⟩ := nonempty.mp ne
  exact Int.le_trans (n_mono (show above R F X ⊆ above R F {x} by scopes)) (sh.2 (s m))

theorem strict_ancestor (x : F i ⊆ X) (sm : F i ≠ X) (a : i ∈ R) :
    n (above R F X) < n (above R F (F i)) :=
  n_lt (by scopes) (by scopes)

theorem Critical.arity (crit : Critical M E H)
    (va : Valid M E R F) (fa : ∀ i, i ∈ R → F i ⊆ E)
    (sh : Short E R F H)
    (cl : Cluster E R F X) (s : X ⊆ E) (ne : X ≠ ∅)
    (fam : Siblings R F X I D) : n I ≤ branching H := by
  obtain ⟨J,z,width,summ⟩ := fam.protect va fa cl s
  obtain ⟨C,g⟩ := (fam.sub z).choose_parts s M summ
  have cap := ancestor_bound sh s ne
  have budget := (fam.sub z).budgets va fa cl s
  have eq : E \ (E \ joined D J) = joined D J := by
    have := sub_trans (fam.sub z).scope s
    sets
  have cover := g.scope (sub_refl _)
  rw [eq] at cover
  have le := con_loss M (E \ joined D J) cover
  have bound : excess M (E \ joined D J) C J ≤ (H : Int) := by
    unfold excess
    omega
  have := crit.few g bound
  unfold branching
  omega

theorem Critical.cluster_bound (crit : Critical M E H)
    (va : Valid M E R F) (fa : ∀ i, i ∈ R → F i ⊆ E)
    (sh : Short E R F H) (k : Nat)
    (cl : Cluster E R F X) (s : X ⊆ E)
    (budget : (H : Int) + 1 ≤ n (above R F X) + (k : Int)) :
    n X ≤ (branching H)^k := by
  induction k generalizing X with
  | zero =>
    rw [Int.pow_zero]
    by_cases ne : X = ∅
    · rw [ne,n_zero]; omega
    have := ancestor_bound sh s ne
    omega
  | succ k ih =>
    by_cases small : n X ≤ 1
    · exact Int.le_trans small (pow_pos H _)
    obtain ⟨I,D,fam,cov⟩ := partition va.lam (show 1 < n X by omega)
    have ar := crit.arity va fa sh cl s (by intro e; rw [e,n_zero] at small; omega) fam
    have per : ∀ i, i ∈ I → n (D i) ≤ (branching H)^k := by
      intro i m
      have child := fam.child i m
      rcases child.type with ⟨x,q⟩|⟨j,w,q⟩
      · rw [q,n_one]; exact pow_pos H k
      · have up := child.small
        have less := child.proper
        rw [q] at up less
        have := strict_ancestor up less w
        rw [q]
        exact ih (Or.inr ⟨j,w,rfl⟩) (fa j w) (by omega)
    have total := join_size D ((branching H)^k) per
    rw [cov] at total
    have mul := Int.mul_le_mul_of_nonneg_right ar
      (show 0 ≤ (branching H)^k by have := pow_pos H k; omega)
    rw [Int.pow_succ,Int.mul_comm]
    exact Int.le_trans total mul

theorem Critical.size (crit : Critical M E H) : n E ≤ sizeBound H := by
  obtain ⟨R,F,va,sh,fa⟩ := crit.1.1.trim
  exact crit.cluster_bound va fa sh (H+1) (Or.inl rfl) (sub_refl _)
    (by have := n_nonneg (above R F E); omega)

/-- In every matroid with exact depth H, a restriction of the very same
depth has size at most the explicit bound and is deletion critical. -/
theorem bounded_restriction (opt : Exact M E H) :
    ∃ X, X ⊆ E ∧ Exact M X H ∧ Critical M X H ∧ n X ≤ sizeBound H := by
  obtain ⟨X,⟨s,t⟩,min⟩ := small_set (fun X => X ⊆ E ∧ Exact M X H) E
    ⟨sub_refl _,opt⟩
  have crit : Critical M X H := by
    refine ⟨t,?_⟩
    intro Y a ne
    obtain ⟨u,e,_,b⟩ := (t.1.restrict a).minimum
    have q : u ≠ (H : Int) := by
      intro w
      rw [w] at e
      exact ne (min Y a ⟨sub_trans a s,e⟩)
    exact ⟨u,by omega,e.1⟩
  exact ⟨X,s,t,crit,crit.size⟩

end Depth.Oracle
