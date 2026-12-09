import ConfinedAnchor
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh
private abbrev modulus:ℕ:=147573952589676412928
private abbrev u:ℕ:=2147483647
private abbrev v:ℕ:=69273665
private def lowR (m:ℕ):ℕ:=400*m*modulus/(41*u+400*v)+1
private def highR (m:ℕ):ℕ:=(400*m*modulus-1)/(39*u+400*v)

private theorem blocked:∀m:Fin 19,∀k:Fin 87,¬(121*2^k.val<100*highR m.val*highR m.val ∧
    50*lowR m.val*lowR m.val<63*2^k.val ∧
    49*2^k.val*u  ≤  400*highR m.val*(m.val*modulus-v*lowR m.val)):=by decide +kernel

theorem confined_lattice_scale {b h t r k e:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s)
    (S:PrimitiveScale b h s t r k e):9688993886471  ≤  r:=by
  by_contra! cap
  have C:=confined_residual fl D S
  have K:(u:ℤ)*4760450081321191489 ≡ -(v:ℤ) [ZMOD 147573952589676412928]:=by decide +kernel
  have CM:=((C.mul_left (u:ℤ)).trans (by simpa only [mul_assoc] using K.mul_right (r:ℤ)))
  have eq:(u:ℤ)*e+(v:ℤ)*r ≡ 0 [ZMOD (modulus:ℤ)]:=by
    simpa [neg_mul] using CM.add_right ((v:ℤ)*r)
  have d:modulus ∣ u*e+v*r:=Nat.dvd_of_mod_eq_zero (by
    have E:(u*e+v*r:ℕ) ≡ 0 [MOD modulus]:=Int.natCast_modEq_iff.mp (by push_cast;exact eq)
    simpa only [Nat.ModEq,Nat.zero_mod] using E)
  obtain ⟨m,H⟩:=d
  have T:u*e+v*r=m*modulus:=by simpa [mul_comm] using H
  have L:=S.ratio_lo
  have U:=S.ratio_hi
  have G:400*m*modulus<(41*u+400*v)*r:=by
    have E:=Nat.mul_lt_mul_of_pos_left U (show 0<u by decide)
    dsimp only [modulus,u,v] at *;omega
  have F:(39*u+400*v)*r<400*m*modulus:=by
    have E:=Nat.mul_lt_mul_of_pos_left L (show 0<u by decide)
    dsimp only [modulus,u,v] at *;omega
  have mc:m<19:=by dsimp only [modulus,u,v] at G;omega
  have low:lowR m ≤ r:=by unfold lowR;rw [Nat.add_one_le_iff,Nat.div_lt_iff_lt_mul (by decide)];simpa only [mul_comm r] using G
  have high:r ≤ highR m:=by unfold highR;apply (Nat.le_div_iff_mul_le (by decide)).mpr;rw [mul_comm];omega
  have bounde:u*e ≤ m*modulus-v*lowR m:=by
    have V:=Nat.mul_le_mul_left v low
    omega
  have Z:=D.packet.box.dispLow
  have M:=D.packet.box.massLow
  have N:=D.packet.box.massHigh
  rw [S.mass_eq] at M N
  rw [S.disp_eq] at Z
  have pos:0<(2:ℝ)^k:=by positivity
  have P:121*2^k<100*r*r:=by
    have A:=(lt_div_iff₀ pos).mp M
    exact_mod_cast (show (121:ℝ)*2^k<100*r*r by nlinarith only [A])
  have Q:50*r*r<63*2^k:=by
    have A:=(div_lt_iff₀ pos).mp N
    exact_mod_cast (show (50:ℝ)*r*r<63*2^k by nlinarith only [A])
  have Z':49*2^k ≤ 400*r*e:=by
    have A:=(le_div_iff₀ pos).mp Z
    exact_mod_cast (show (49:ℝ)*2^k ≤ 400*r*e by linarith only [A])
  have kc:k<87:=by
    by_contra! large
    have I:=Nat.pow_le_pow_right (by decide : 0<2) large
    have B:=Nat.mul_self_le_mul_self (show r ≤ 9688993886470 by omega)
    norm_num at I B
    nlinarith only [I,B,P]
  apply blocked ⟨m,mc⟩ ⟨k,kc⟩
  change 121*2^k<100*highR m*highR m ∧ 50*lowR m*lowR m<63*2^k ∧ _
  refine ⟨P.trans_le ?_,lt_of_le_of_lt ?_ Q,?_⟩
  · simpa only [mul_assoc] using Nat.mul_le_mul_left 100 (Nat.mul_self_le_mul_self high)
  · simpa only [mul_assoc] using Nat.mul_le_mul_left 50 (Nat.mul_self_le_mul_self low)
  · have V:400*(r*(u*e)) ≤ 400*(highR m*(m*modulus-v*lowR m)):=Nat.mul_le_mul_left 400 (Nat.mul_le_mul high bounde)
    simpa only [mul_assoc,mul_left_comm,mul_comm] using (Nat.mul_le_mul_right u Z').trans (by simpa only [mul_assoc,mul_left_comm,mul_comm] using V : 400*r*e*u ≤ 400*highR m*(m*modulus-v*lowR m))

#print axioms confined_lattice_scale
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
