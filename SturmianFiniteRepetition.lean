import MechanicalDigitStrips
import RotationBestApproximation
import SturmianRepeatSchedule
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation

theorem apart {α β : ℝ} (v : Pair α) {i j : ℕ} {m n : ℤ} (ij : i < j)
    (close : |(orbit α β j-n)-(orbit α β i-m)| < |err α v.q v.p|) :
    i+v.r ≤ j := by
  by_contra! short
  have a:=v.best ((j:ℤ)-i) (n-m) (by omega) (by omega)
  have eq:(((j:ℤ)-i:ℤ):ℝ)*α-((n-m:ℤ):ℝ)=(orbit α β j-n)-(orbit α β i-m):=by
    unfold orbit;push_cast;ring
  rw [eq] at a
  exact not_lt_of_ge a close

theorem equal_time {x : ℝ} {m n : ℤ} (ne : (x-m)-(x-n)≠0)
    (short : |(x-m)-(x-n)| < 1) : False := by
  have eq:(x-m)-(x-n)=((n-m:ℤ):ℝ):=by push_cast;ring
  rw [eq] at short ne
  have z: n-m≠0:=by exact_mod_cast ne
  have a:=abs_lt.mp short
  have l:(-1:ℤ) < n-m:=by exact_mod_cast a.1
  have h:n-m < 1:=by exact_mod_cast a.2
  omega

theorem same_times {α β : ℝ} (v : Pair α) (i j : ℕ) (ij : i < j)
    (hi : hit α β v.q v.p i) (hj : hit α β v.q v.p j) : i+v.r ≤ j := by
  have nz:err α v.q v.p ≠ 0:=fun h=>by have g:=v.opposite;rw [h,zero_mul] at g;exact lt_irrefl _ g
  obtain ⟨n,m,close⟩:=strip_difference nz hj hi
  exact apart v ij close

theorem neighboring_times {α β : ℝ} (irr : Irrational α) (v : Pair α) (i j : ℕ)
    (hi : hit α β v.r v.b i) (hj : hit α β (v.next irr).r (v.next irr).b j) :
    i+v.r ≤ j ∨ j+v.r ≤ i := by
  obtain ⟨m,n,ne,small⟩:=opposite_difference (v.next irr).opposite hi hj
  have close:=small.trans_le (v.length_bound irr)
  rcases lt_trichotomy i j with lt|eq|gt
  · left;apply apart (m:=m) (n:=n) v lt
    rwa [abs_sub_comm]
  · subst j
    exact False.elim (equal_time ne (close.trans v.small))
  · exact Or.inr (apart v gt close)

theorem finite_sturmian_repeat {α : ℝ} (irr : Irrational α) (lo : 1/6 < α) (hi : α < 1/5)
    (β : ℝ) (C : ℕ) : repeatWithin (digit α β) C (400*(C+3)) := by
  let v:=Pair.chain irr lo hi
  refine schedule_repeat _ (fun k=>(v k).q) (fun k=>hit α β (v k).q (v k).p) C rfl
    (fun k=>(v k).ascending) ?_ (fun k=>copy_block α β (v k).q (v k).p)
    (fun k=>same_times (v k)) (fun k=>neighboring_times irr (v k))
  intro k
  let w:=v k
  change w.q+w.coefficient*w.r=w.r+w.q ∨ 2*w.r+w.q ≤ w.q+w.coefficient*w.r
  rcases (w.coeff_pos).eq_or_lt with eq|lt
  · left;rw [←eq,one_mul,Nat.add_comm]
  · right
    have h:=Nat.mul_le_mul_right w.r (show 2 ≤ w.coefficient by omega)
    omega

#print axioms finite_sturmian_repeat
end MinkowskiSeparation.MixedGrowth.Chords.Rotation

