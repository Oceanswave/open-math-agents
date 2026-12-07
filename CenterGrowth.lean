import ThinNeighbors
namespace MinkowskiLocalSlopes.Mesh

def den (n j : ℕ) := (vertex n j).2

theorem ratio (n j : ℕ) (valid : j<2^n) :
    den n (j+1) ≤ (n+1)*den n j ∧ den n j ≤ (n+1)*den n (j+1) := by
  induction n generalizing j with
  | zero=>have z : j=0 := by simpa using valid
          subst j;decide
  | succ n ih=>
    have limit : j/2<2^n := by rw [pow_succ] at valid;omega
    obtain ⟨a,b⟩:=ih _ limit
    have stay (u v : ℕ) : u ≤ (n+1+1)*(u+v) := by
      exact (Nat.le_add_right u v).trans (Nat.le_mul_of_pos_left _ (by omega))
    rcases Nat.mod_two_eq_zero_or_one j with h|h
    · have x : j=2*(j/2) := by omega
      have y : j+1=2*(j/2)+1 := by omega
      change _ ∧ _
      simp only [den] at *
      rw [(congrArg (vertex (n+1)) y).trans (odd_vertex n _),(congrArg (vertex (n+1)) x).trans (even_vertex n _)]
      simp only [add]
      constructor
      · rw [Nat.add_mul,Nat.one_mul];omega
      · exact stay _ _
    · have x : j=2*(j/2)+1 := by omega
      have y : j+1=2*(j/2+1) := by omega
      simp only [den] at *
      rw [(congrArg (vertex (n+1)) y).trans (even_vertex n _),(congrArg (vertex (n+1)) x).trans (odd_vertex n _)]
      simp only [add]
      constructor
      · simpa [Nat.add_comm (vertex n (j/2)).2] using stay (vertex n (j/2+1)).2 (vertex n (j/2)).2
      · rw [Nat.add_mul,Nat.one_mul];omega

theorem walk (n j d : ℕ) (limit : j+d ≤ 2^n) :
    den n (j+d) ≤ (n+1)^d*den n j ∧ den n j ≤ (n+1)^d*den n (j+d) := by
  induction d with
  | zero=>simp
  | succ d ih=>
    obtain ⟨a,b⟩:=ih (by omega)
    obtain ⟨l,r⟩:=ratio n (j+d) (by omega)
    rw [Nat.add_succ,pow_succ]
    constructor
    · calc
        _  ≤  (n+1)*den n (j+d) := l
        _  ≤  (n+1)*((n+1)^d*den n j) := Nat.mul_le_mul_left _ a
        _ = _ := by ring
    · calc
        _  ≤  (n+1)^d*den n (j+d) := b
        _  ≤  (n+1)^d*((n+1)*den n (j+d+1)) := Nat.mul_le_mul_left _ r
        _ = _ := by ring

theorem close_four {n i j : ℕ} (ic : i ≤ 2^n) (jc : j ≤ 2^n) (il : i ≤ j+4) (jl : j ≤ i+4) :
    den n i ≤ (n+1)^4*den n j := by
  rcases le_total i j with le|le
  · have id : i+(j-i)=j := by omega
    have bound:=(walk n i (j-i) (by omega)).2
    rw [id] at bound
    exact bound.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  · have id : j+(i-j)=i := by omega
    have bound:=(walk n j (i-j) (by omega)).1
    rw [id] at bound
    exact bound.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))

def CenterGrowth : Prop := ∃ base : ℕ,∀ n>base,∀ u∈CapturedTuple.live n,
    u.2.2.2.2<2^n ∧ ((n+1)^4)^2*2^n<den n u.2.2.2.2*den n (u.2.2.2.2+1)

theorem center_implies_thin (growth : CenterGrowth) : ThinNeighbors := by
  obtain ⟨base,gr⟩:=growth
  refine ⟨base,?_⟩
  intro n hn u hu j jb left right
  obtain ⟨ub,product⟩:=gr n hn u hu
  have a:=close_four ub.le jb.le right left
  have b:=close_four (n:=n) (i:=u.2.2.2.2+1) (j:=j+1) (by omega) (by omega) (by omega) (by omega)
  by_contra! low
  change den n j*den n (j+1) ≤ 2^n at low
  have upper:=Nat.mul_le_mul a b
  have reorder : (n+1)^4*den n j*((n+1)^4*den n (j+1))=((n+1)^4)^2*(den n j*den n (j+1)) := by ring
  rw [reorder] at upper
  exact (not_lt_of_ge (upper.trans (Nat.mul_le_mul_left _ low))) product
end MinkowskiLocalSlopes.Mesh
