import PrimitiveReversalPacket
import NearRankDeterminant
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

structure PrimitiveScale (b h : ℕ) (s : Bool) (t r k e : ℕ) : Prop where
  depth : level b = t + t + k
  bits : 14 ≤ t + k
  mass_eq : mass b h = (r:ℝ)^2 / 2^k
  disp_eq : z b h s = (r:ℝ)*e / 2^k
  ratio_lo : 39*r < 400*e
  ratio_hi : 400*e < 41*r
  coprime : e.Coprime r
  code : (e:ℤ) ≡ signedAnchor h s*r [ZMOD (2:ℤ)^(t+k)]

theorem primitive_scale {b h t r:ℕ} {s:Bool} (data:ReversalPacket b h s)
    (factor:qden b h=2^t*r) (odd:Odd r) : ∃ k e, PrimitiveScale b h s t r k e := by
  have rp:0<r:=by obtain ⟨i,I⟩:=odd;omega
  let p:ℕ:=(vertex (level b) (anchor h)).1
  have qpos:0<qden b h:=positive _ _
  have H:=data.box.massHigh
  unfold mass at H
  have P:0<(2:ℝ)^level b:=by positivity
  have H':50*(qden b h)^2<63*2^(level b):=by
    have v:=(div_lt_iff₀ P).mp H
    exact_mod_cast (show (50:ℝ)*(qden b h:ℝ)^2<63*(2:ℝ)^level b by linarith only [v])
  have room:t+t≤level b:=by
    by_contra! sm
    have a:=Nat.pow_le_pow_right (by decide : 0<2) (show level b+1≤t+t by omega)
    rw [pow_succ,pow_add] at a
    have le:2^t≤qden b h:=by rw [factor];exact Nat.le_mul_of_pos_right _ rp
    have b':=Nat.mul_self_le_mul_self le
    rw [pow_two] at H'
    omega
  let k:=level b-(t+t)
  have dep:level b=t+t+k:=by dsimp [k];omega
  have late:22865466<level b+4:=reversal_frontier_20000000 data.edge
  have nsplit:level b=t+(t+k):=by omega
  let v:ℤ:=if s then -(p:ℤ) else p
  let E:ℤ:=signedAnchor h s*r+(2:ℤ)^(t+k)*v
  have id:residual b h s=(2:ℤ)^t*E:=by
    have R:fanResidual (level b) (2*h)=(anchor h:ℤ)*(qden b h)-(2:ℤ)^(level b)*p:=rfl
    have F:(qden b h:ℤ)=(2:ℤ)^t*r:=by exact_mod_cast factor
    cases s <;> simp only [residual,Bool.false_eq_true,if_false,if_true,R,signedAnchor,E,v,F] <;>
      rw [show (2:ℤ)^level b=2^t*2^(t+k) by rw [←pow_add,←nsplit]] <;> ring
  have F:(qden b h:ℤ)=(2:ℤ)^t*r:=by exact_mod_cast factor
  obtain ⟨L,U⟩:=residual_integer_box data.box
  rw [F,id] at L U
  have T:0<(2:ℤ)^t:=by positivity
  have l:39*(r:ℤ)<400*E:=by apply (mul_lt_mul_iff_right₀ T).mp;linear_combination L
  have u:400*E<41*(r:ℤ):=by apply (mul_lt_mul_iff_right₀ T).mp;linear_combination U
  let e:=E.toNat
  have ep:(e:ℤ)=E:=Int.toNat_of_nonneg (by omega)
  have Fr:(qden b h:ℝ)=(2:ℝ)^t*r:=by exact_mod_cast factor
  have Nr:(2:ℝ)^level b=(2:ℝ)^t*2^t*2^k:=by rw [dep,pow_add,pow_add]
  have Dr:(residual b h s:ℝ)=(2:ℝ)^t*e:=by
    have D:residual b h s=(2:ℤ)^t*(e:ℤ):=by rw [ep];exact id
    exact_mod_cast D
  have coord:=residual_identity b h s
  rw [Fr,Dr,Nr] at coord
  have cm:mass b h=(r:ℝ)^2/2^k:=by unfold mass;rw [Fr,Nr];field_simp
  have cz:z b h s=(r:ℝ)*e/2^k:=by
    apply (eq_div_iff (by positivity)).mpr
    apply (mul_left_cancel₀ (show (2:ℝ)^t*2^t≠0 by positivity))
    linear_combination -coord
  have Eform:(e:ℤ)=signedAnchor h s*r+(2:ℤ)^(t+k)*v:=ep
  have cop:r.Coprime p:=Nat.Coprime.of_dvd_left (show r∣qden b h by rw [factor];exact dvd_mul_left ..)
    (MinkowskiSeparation.Stern.coprime_vertex _ _ (inner_fit data.window))
  have punit:IsUnit (p:ZMod r):=(ZMod.isUnit_iff_coprime _ _).mpr cop.symm
  have two:IsUnit (2:ZMod r):=(ZMod.isUnit_iff_coprime 2 r).mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨i,I⟩:=odd;omega))
  have unit:IsUnit (v:ZMod r):=by cases s <;> simpa [v] using punit
  have modr:=congrArg (fun x:ℤ => (x:ZMod r)) Eform
  push_cast at modr
  rw [ZMod.natCast_self,mul_zero,zero_add] at modr
  have C:e.Coprime r:=(ZMod.isUnit_iff_coprime _ _).mp (modr ▸ (two.pow _).mul unit)
  refine ⟨k,e,dep,by omega,cm,cz,?_,?_,C,?_⟩
  · exact_mod_cast (show 39*(r:ℤ)<400*(e:ℤ) by rwa [ep])
  · exact_mod_cast (show 400*(e:ℤ)<41*(r:ℤ) by rwa [ep])
  · apply Int.modEq_iff_dvd.mpr
    exact ⟨-v,by rw [Eform];ring⟩

#print axioms primitive_scale
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
