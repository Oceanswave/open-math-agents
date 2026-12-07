import CenteredItinerary
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh

def Track (s:Box) (x:ℝ) := (s.a:ℝ) ≤ x*s.b ∧ x*s.d ≤ s.c ∧ (s.j:ℝ) ≤ s.m*x ∧ (s.m:ℝ)*x ≤ s.j+1
def Touch (s:Box) := 27549*s.m ≤ 65536*(s.j+1) ∧ 65536*s.j ≤ 27550*s.m
def Live (s:Box) := Touch s ∧ s.a*s.m ≤ (s.j+1)*s.b ∧ s.j*s.d ≤ s.c*s.m
instance (s:Box) : Decidable (Live s):=by unfold Live Touch;infer_instance

private theorem up_left {s:Box} {x:ℝ} (h:Track s.left x ∧ Touch s.left) : Track s x ∧ Touch s := by
  obtain ⟨⟨a,c,l,r⟩,⟨t,u⟩⟩:=h
  simp only [Box.left,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at a c l r t u
  refine ⟨⟨a,?_,?_,?_⟩,⟨?_,?_⟩⟩
  · nlinarith only [a,c]
  · nlinarith only [l]
  · nlinarith only [r]
  · omega
  · omega

private theorem up_right {s:Box} {x:ℝ} (h:Track s.right x ∧ Touch s.right) : Track s x ∧ Touch s := by
  obtain ⟨⟨a,c,l,r⟩,⟨t,u⟩⟩:=h
  simp only [Box.right,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at a c l r t u
  refine ⟨⟨?_,c,?_,?_⟩,⟨?_,?_⟩⟩
  · nlinarith only [a,c]
  · nlinarith only [l]
  · nlinarith only [r]
  · omega
  · omega

theorem track_ancestor {k i t:ℕ} {x:ℝ} (h:Track (mesh (k+t) i) x ∧ Touch (mesh (k+t) i)) :
    Track (mesh k (i/2^t)) x ∧ Touch (mesh k (i/2^t)) := by
  induction t generalizing i with
  | zero=>simpa using h
  | succ t ih=>
    have prior : Track (mesh (k+t) (i/2)) x ∧ Touch (mesh (k+t) (i/2)):=by
      by_cases even : i%2=0
      · have e : i=2*(i/2):=by omega
        have a:mesh (k+(t+1)) i=(mesh (k+t) (i/2)).left:=by nth_rw 1 [e];exact mesh_left .. 
        exact up_left (a ▸ h)
      · have e : i=2*(i/2)+1:=by omega
        have a:mesh (k+(t+1)) i=(mesh (k+t) (i/2)).right:=by nth_rw 1 [e];exact mesh_right ..
        exact up_right (a ▸ h)
    simpa only [Nat.div_div_eq_div_mul,pow_succ',Nat.mul_comm 2 (2^t)] using ih prior

theorem live_of_track {s:Box} {x:ℝ} (h:Track s x ∧ Touch s) : Live s := by
  obtain ⟨⟨a,c,l,r⟩,win⟩:=h
  refine ⟨win,?_,?_⟩
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) s.m),
        mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α:=ℝ) s.b)] : (s.a:ℝ)*s.m ≤ ((s.j:ℝ)+1)*s.b)
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α:=ℝ) s.m),
        mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) s.d)] : (s.j:ℝ)*s.d ≤ (s.c:ℝ)*s.m)

theorem track_of_live {n i:ℕ} (hi:i<2^n) (h:Live (mesh n i)) : ∃ x:ℝ,Track (mesh n i) x ∧ Touch (mesh n i) := by
  let s:=mesh n i
  obtain ⟨win,l,r⟩:=h
  have b : 0<(s.b:ℝ):=by exact_mod_cast positive n i
  have d : 0<(s.d:ℝ):=by exact_mod_cast positive n (i+1)
  have m : 0<(s.m:ℝ):=by exact_mod_cast (show 0<2^n by positivity)
  have det : (s.b:ℝ)*s.c=s.a*s.d+1:=by exact_mod_cast oriented n i hi
  have L : (s.a:ℝ)*s.m ≤ ((s.j:ℝ)+1)*s.b:=by exact_mod_cast l
  have R : (s.j:ℝ)*s.d ≤ (s.c:ℝ)*s.m:=by exact_mod_cast r
  let x:=max ((s.a:ℝ)/s.b) ((s.j:ℝ)/s.m)
  have x1 : x ≤ (s.c:ℝ)/s.d:=max_le ((div_le_div_iff₀ b d).mpr (by nlinarith only [det])) ((div_le_div_iff₀ m d).mpr R)
  have x2 : x ≤ ((s.j:ℝ)+1)/s.m:=max_le ((div_le_div_iff₀ b m).mpr L) (by gcongr <;> linarith)
  refine ⟨x,⟨(div_le_iff₀ b).mp (le_max_left ..),(le_div_iff₀ d).mp x1,?_,?_⟩,win⟩
  · simpa only [mul_comm x] using (div_le_iff₀ m).mp (show (s.j:ℝ)/s.m ≤ x from le_max_right ..)
  · simpa only [mul_comm x] using (le_div_iff₀ m).mp x2

def UniqueAt (n j:ℕ) := ∀ i:ℕ,i<2^n → Live (mesh n i) → i=j

end MinkowskiSeparation.CenterGrowth

