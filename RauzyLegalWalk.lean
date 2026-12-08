import RauzyLegalFactors
import RauzyFareyReturns
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

theorem shifted_profile {k L h t:ℤ} (lp:0<L):
    profile k L (phase k L h 1) t=profile k L h (t+1)-profile k L h 1:=by
  let q:=(h+k)/L
  have decomp:=Int.mul_ediv_add_emod (h+k) L
  have eq:h+(t+1)*k=((h+k)%L+t*k)+L*q:=by dsimp [q];linear_combination -decomp
  unfold phase profile
  simp only [one_mul,eq,Int.add_mul_ediv_left _ _ lp.ne']
  dsimp [q];ring

def Walk (k L:ℤ) (H:ℕ→ℤ):Prop:=∀t:ℕ,
    0≤H t ∧ H t<L ∧ coincides k L (L-2) (phase k L (H t) 1) (H (t+1))

theorem legal_walk {α:ℝ} (x:FareyBracket α) (irr:Irrational α) {Q:ℕ→ℤ} (legal:shortCounts α Q (x.m+x.n)):
    ∃H:ℕ→ℤ,Walk (x.a+x.b) (x.m+x.n:ℕ) H ∧
      ∀b t:ℕ,t<x.m+x.n → profile (x.a+x.b) (x.m+x.n:ℕ) (H b) t=subcounts Q b t:=by
  let L:=x.m+x.n
  have two:2≤L:=by dsimp [L];have:=x.mp;have:=x.np;omega
  have each (b:ℕ):∃h:ℤ,0≤h ∧ h<(L:ℤ) ∧ ∀t<L,profile (x.a+x.b) L h t=subcounts Q b t:=by
    obtain ⟨h,hz,hl,match_⟩:=legal_factor x irr legal b (L-1) (by omega : L-1<L)
    exact ⟨h,hz,hl,fun t ht=>match_ _ (by omega)⟩
  choose H hz hl same using each
  refine ⟨H,fun b=>⟨hz b,hl b,?_⟩,same⟩
  intro t tz fit
  let u:=t.toNat
  have val:(u:ℤ)=t:=Int.toNat_of_nonneg tz
  have ul:u+1<L:=by omega
  have one:=same b 1 (by omega)
  norm_num only [Nat.cast_one] at one
  have after:=same b (u+1) ul
  have before:=same (b+1) u (by omega)
  rw [←val,shifted_profile (by exact_mod_cast (by omega : 0<L))]
  rw [show (u:ℤ)+1=((u+1:ℕ):ℤ) by push_cast;rfl,after,one,before]
  have join:=subcounts_join Q b 1 u
  rw [Nat.add_comm 1 u] at join
  omega

theorem continuation {k L m a:ℤ} (kp:0<k) (kl:k<L) (det:k*m+1=a*L) {H:ℕ→ℤ} (walk:Walk k L H) (t:ℕ):
    phase k L (H t) 1=H (t+1) ∨ central k (phase k L (H t) 1) ∧ central k (H (t+1)):=by
  have lp:=kp.trans kl
  exact (geometric_collision kp kl det (Int.emod_nonneg _ lp.ne') (Int.emod_lt_of_pos _ lp) (walk _).1 (walk _).2.1).mp (walk t).2.2

#print axioms shifted_profile
#print axioms legal_walk
#print axioms continuation
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

