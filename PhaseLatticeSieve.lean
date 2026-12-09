import IntegerPhaseBudget
import ConfinedAnchor
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh

def loIndex (m:ℕ):ℕ := ((400*68719476769+41*31)*m)/(41*2147483647+400*69273665)+1
def hiIndex (m:ℕ):ℕ := (((400*68719476769+39*31)*m)-1)/(39*2147483647+400*69273665)

def phaseFits (n r e:ℕ):Bool :=
  let p:=phaseWeights r n ((r-e)/2) 1 1
  decide (49*p.2^2+400*p.1*p.2 < 50+504*2^(n+1))

def candidate (cap m j:ℕ):Bool :=
  let r:=2147483647*j-31*m
  let e:=68719476769*m-69273665*j
  let sq:=r*r
  let P:=2^sq.log2
  r≤cap && r%2==1 && 121*P<100*sq && 50*sq<63*P &&
    49*P≤400*r*e && 8*r*e<P && e.gcd r==1 &&
    phaseFits 128 r e && phaseFits 352 r e

def slicePass (cap m:ℕ):Bool :=
  (List.range (hiIndex m+1-loIndex m)).all (fun i=> !(candidate cap m (loIndex m+i)))

theorem slice_elim {cap m j:ℕ} (check:slicePass cap m=true)
    (lo:loIndex m≤j) (hi:j≤hiIndex m) : candidate cap m j=false := by
  have hit:=List.all_eq_true.mp check (j-loIndex m) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le lo,Bool.not_eq_true'] at hit

theorem lattice_coordinates {b h t r k e:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s)
    (S:PrimitiveScale b h s t r k e) : ∃m j:ℕ,
    2147483647*j=r+31*m ∧ 68719476769*m=e+69273665*j ∧
    loIndex m≤j ∧ j≤hiIndex m ∧ 400*147573952589676412928*m<115756295527*r := by
  obtain ⟨u,H⟩:=Int.modEq_iff_dvd.mp (confined_residual fl D S)
  let w:ℤ:=69273666*r-2147483647*u
  have T:2147483647*(e:ℤ)+69273665*r=147573952589676412928*w:=by
    dsimp only [w];linear_combination -2147483647*H
  have wp:0≤w:=by omega
  let m:=w.toNat
  have M:(m:ℤ)=w:=Int.toNat_of_nonneg wp
  let u':ℤ:=4611685951855394785*w-2164802*r-67108863*e
  have J:2147483647*u'=(r:ℤ)+31*w:=by dsimp only [u'];linear_combination -67108863*T
  have jp:0≤u':=by omega
  let j:=u'.toNat
  have V:(j:ℤ)=u':=Int.toNat_of_nonneg jp
  have D1:2147483647*j=r+31*m:=by exact_mod_cast (show 2147483647*(j:ℤ)=(r:ℤ)+31*m by rw [M,V,J])
  have D2:68719476769*m=e+69273665*j:=by
    exact_mod_cast (show 68719476769*(m:ℤ)=(e:ℤ)+69273665*j by rw [M,V];omega)
  have L:=S.ratio_lo
  have U:=S.ratio_hi
  refine ⟨m,j,D1,D2,?_,?_,?_⟩
  · unfold loIndex;omega
  · unfold hiIndex;omega
  · omega

theorem passes_necessary_tests {b h t r k e cap:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s)
    (odd:Odd r) (S:PrimitiveScale b h s t r k e) (max_:r≤cap) {m j:ℕ}
    (re:2147483647*j=r+31*m) (er:68719476769*m=e+69273665*j) :
    candidate cap m j=true := by
  have R:2147483647*j-31*m=r:=by omega
  have E:68719476769*m-69273665*j=e:=by omega
  have dp:0<(2:ℝ)^k:=by positivity
  have G:=D.packet.box.massLow
  have H:=D.packet.box.massHigh
  have Z:=D.packet.box.dispLow
  have W:=D.packet.box.dispHigh
  rw [S.mass_eq] at G H
  rw [S.disp_eq] at Z W
  have g:= (lt_div_iff₀ dp).mp G
  have h':= (div_lt_iff₀ dp).mp H
  have z':= (le_div_iff₀ dp).mp Z
  have w':= (div_lt_iff₀ dp).mp W
  have A:121*2^k<100*(r*r):=by exact_mod_cast (show (121:ℝ)*2^k<100*((r:ℝ)*r) by nlinarith only [g])
  have B:50*(r*r)<63*2^k:=by exact_mod_cast (show (50:ℝ)*((r:ℝ)*r)<63*2^k by nlinarith only [h'])
  have C:49*2^k≤400*r*e:=by exact_mod_cast (show (49:ℝ)*2^k≤400*(r:ℝ)*e by nlinarith only [z'])
  have F:8*r*e<2^k:=by exact_mod_cast (show (8:ℝ)*(r:ℝ)*e<2^k by nlinarith only [w'])
  have non:r*r≠0:=by obtain ⟨v,V⟩:=odd;exact Nat.mul_ne_zero (by omega) (by omega)
  have K:(r*r).log2=k:=(Nat.log2_eq_iff non).mpr ⟨by omega,by rw [pow_succ];omega⟩
  have par:r%2=1:=by obtain ⟨a,a'⟩:=odd;omega
  have late:=reversal_frontier_20000000 D.packet.edge
  have dep:=S.depth
  unfold level at late dep
  have fit (n:ℕ) (small:n≤352):phaseFits n r e=true:=by
    exact decide_eq_true (primitive_phase_budget fl D odd S n (by omega) (by omega))
  simp only [candidate,R,E,K,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨max_,par⟩,A⟩,B⟩,C⟩,F⟩,S.coprime⟩,fit 128 (by decide)⟩,fit 352 (by decide)⟩

#print axioms lattice_coordinates
#print axioms passes_necessary_tests
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
