/-
A circuit on n labels needs height at least ceil(log_2 n). At each
cluster use the number of labels minus the count of contained rows as
a budget. Every row with the same scope costs one level.
-/
import Size
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {D : α → S α} {H : Nat}

theorem pow_two_bigger (k : Nat) : (k : Int) + 1 ≤ (2 : Int)^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Int.pow_succ]; omega

theorem pow_two_mono {j k : Nat} (s : j ≤ k) : (2 : Int)^j ≤ (2 : Int)^k := by
  have p := pow_two_bigger j
  have q := pow_two_bigger (k-j)
  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ (2 : Int)^(k-j) by omega)
    (show 0 ≤ (2 : Int)^j by omega)
  rw [Int.mul_one,← Int.pow_add,Nat.add_sub_of_le s] at this
  exact this

theorem circuit_slack (circ : Circ M E) (va : Valid M E R F)
    (s : X ⊆ E) (ne : X ≠ ∅) :
    1 ≤ n X - n (below R F X) := by
  have c := circ.1
  have b := va.share X
  have a := circ.proper (sub_sd E X) (by sets)
  unfold Indep at a
  unfold loss at b
  rw [n_sd s] at a
  omega

theorem sum_slack (va : Valid M E R F) {I : S α}
    (fam : Siblings R F X I D)
    (s : ∀ i, i ∈ I → n (D i) ≤ (n (D i) - n (below R F (D i))) * d) :
    n (joined D I) ≤ (n (joined D I) - n (internal R F D I)) * d := by
  by_cases ne : I = ∅
  · have e : joined D I = ∅ := by apply s_ext.mpr; intro x; simp [mem_join,ne]
    have f : internal R F D I = ∅ := by apply s_ext.mpr; intro x; simp [mem_internal,ne]
    rw [e,f,n_zero,Int.sub_self,Int.zero_mul]
    omega
  obtain ⟨i,m⟩ := nonempty.mp ne
  have ih := sum_slack va (fam.sub (sub_sd I {i})) (fun j p => s j p.1)
  have u := s i m
  have w := fam.erase_rows va m
  have v : D i ⊆ joined D I := fun _ h => ⟨i,m,h⟩
  have a : n (joined D I) = n (joined D (I \ {i})) + n (D i) := by
    rw [fam.erase m,n_sd v]; omega
  rw [show n (joined D I) - n (internal R F D I) =
      (n (joined D (I \ {i})) - n (internal R F D (I \ {i}))) +
      (n (D i) - n (below R F (D i))) by omega,Int.add_mul]
  omega
termination_by (n I).toNat
decreasing_by have := n_erase m; have := n_nonneg (I \ {i}); omega

def strictUp (R : S α) (F : α → S α) (X : S α) := above R F X \ below R F X

theorem Siblings.internal_bound (fam : Siblings R F X I D)
    (va : Valid M E R F) (cover : joined D I = X) :
    n (below R F X) ≤ n (internal R F D I) + n (above R F X ∩ below R F X) := by
  have s : below R F X ⊆ internal R F D I ∪ (above R F X ∩ below R F X) := by
    intro i m
    by_cases b : F i = X
    · exact Or.inr ⟨⟨m.1,by rw [b]; exact sub_refl _⟩,m⟩
    obtain ⟨x,_,y⟩ := va.share.edge_hits m.1
    have u : x ∈ joined D I := by rw [cover]; exact m.2 y
    obtain ⟨j,p,q⟩ := mem_join.mp u
    exact Or.inl ⟨m.1,j,p,(fam.child j p).full i m.1 m.2 b ⟨x,y,q⟩⟩
  exact Int.le_trans (n_mono s) (n_un _ _)

theorem slack_estimate (u : 1 ≤ d) (h : Nat) :
    d + (h : Int) ≤ d * (2 : Int)^h := by
  have a := Int.mul_le_mul_of_nonneg_left (pow_two_bigger h) (show 0 ≤ d by omega)
  rw [Int.mul_add,Int.mul_one] at a
  have b := Int.mul_le_mul_of_nonneg_right u (show 0 ≤ (h : Int) by omega)
  rw [Int.one_mul] at b
  omega

theorem circuit_cluster (circ : Circ M E) (va : Valid M E R F)
    (sh : Short E R F H) {X : S α} (s : X ⊆ E) (ne : X ≠ ∅)
    (k : Nat) (time : (H : Int) ≤ n (strictUp R F X) + (k : Int)) :
    n X ≤ (n X - n (below R F X)) * (2 : Int)^k := by
  have slack := circuit_slack circ va s ne
  by_cases small : n X ≤ 1
  · have := pow_two_bigger k
    have := Int.mul_le_mul_of_nonneg_right slack (show 0 ≤ (2 : Int)^k by omega)
    rw [Int.one_mul] at this
    omega
  obtain ⟨I,D,fam,cov⟩ := partition va.lam (show 1 < n X by omega)
  let e := n (above R F X ∩ below R F X)
  have nn : 0 ≤ e := n_nonneg _
  have eq : n (strictUp R F X) + e = n (above R F X) := by
    have q : strictUp R F X = above R F X \ (above R F X ∩ below R F X) := by
      unfold strictUp; scopes
    rw [q,n_sd (show above R F X ∩ below R F X ⊆ above R F X by sets)]
    unfold e; omega
  have room := ancestor_bound sh s ne
  let r := k - e.toNat
  have dt : (r : Int) + e = (k : Int) := by unfold r; omega
  have child : ∀ i, i ∈ I → n (D i) ≤
      (n (D i) - n (below R F (D i))) * ((2 : Int)^r) := by
    intro i m
    have c := fam.child i m
    have a : above R F X ⊆ strictUp R F (D i) := by
      have := c.proper
      have := c.small
      unfold strictUp; scopes
    have sub := n_mono a
    exact circuit_cluster circ va sh (sub_trans c.small s) (nonempty_of (fam.root i m))
      r (by omega)
  have total := sum_slack va fam child
  rw [cov] at total
  have inc := fam.internal_bound va cov
  have g := slack_estimate slack e.toNat
  rw [Int.toNat_of_nonneg nn] at g
  have le : n X - n (internal R F D I) ≤
      (n X - n (below R F X)) * (2 : Int)^e.toNat := by unfold e at *; omega
  have nn2 : 0 ≤ (2 : Int)^r := by have := pow_two_bigger r; omega
  have c := Int.mul_le_mul_of_nonneg_right le nn2
  rw [Int.mul_assoc,← Int.pow_add,show e.toNat + r = k by omega] at c
  exact Int.le_trans total c
termination_by (n X).toNat
decreasing_by have := n_lt c.small c.proper; have := n_nonneg (D i); omega

theorem circuit_bound (tr : HasTree M E H) (s : C ⊆ E) (circ : Circ M C) :
    n C ≤ (2 : Int)^H := by
  obtain ⟨R,F,va,sh,fa⟩ := (tr.restrict s).trim
  have q := circuit_cluster circ va sh (sub_refl C) circ.ne H
    (by have := n_nonneg (strictUp R F C); omega)
  have a : below R F C = R := by scopes
  rw [a,va.size,show n C - M C = 1 by have := circ.1; omega,Int.one_mul] at q
  exact q

end Depth.Oracle
