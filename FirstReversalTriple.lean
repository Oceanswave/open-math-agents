import SingleBirthFanTest
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem even_disp (n j:ℕ):disp (n+1) (2*j)=disp n j:=by
  unfold disp point;rw [even_vertex,pow_succ];push_cast;field_simp

theorem seed_disp_ne {k j:ℕ} (l:13*2^k≤j) (r:j≤14*2^k):disp (5+k) j≠0:=by
  have fit:=seed_fits k
  have z:=seed_nonzero MinkowskiConstruction.exists_question k j l r
  rw [(mesh_value MinkowskiConstruction.exists_question (by omega : j≤2^(5+k))).2] at z
  exact sub_ne_zero.mpr z

def flip (n j:ℕ):Prop:=
  (0<disp n j ∧ 0<disp n (j+1) ∧ disp (n+1) (2*j+1)<0) ∨
  (disp n j<0 ∧ disp n (j+1)<0 ∧ 0<disp (n+1) (2*j+1))

theorem reversed_iff_flip:
    reversedRow ↔ ∃ k j:ℕ,13*2^k≤j ∧ j < 14*2^k ∧ flip (5+k) j := by
  classical
  constructor
  · intro rev
    obtain ⟨n,i,v⟩:=integer_row_adjacent.mp rev
    obtain ⟨j,_,_,good⟩:=edge_at_all_depths v 5
    have any_:∃ k:ℕ,∃ j:ℕ,reversedEdge (5+k) j:=⟨n,j,Nat.add_comm n 5 ▸ good⟩
    let k:=Nat.find any_
    obtain ⟨i,hit⟩:=Nat.find_spec any_
    change reversedEdge (5+k) i at hit
    cases eq:k with
    | zero=>
      rw [eq] at hit
      obtain ⟨l,r⟩:=interior_indices hit
      norm_num at l r;omega
    | succ p=>
      have prev:p<Nat.find any_:=by change p < k;omega
      have no:=Nat.find_min any_ prev
      rw [eq] at hit
      obtain ⟨⟨low,high⟩,pos,neg⟩:=(seed_edge_signs.mp hit)
      rw [←Nat.add_assoc 5 p 1] at pos neg
      rw [pow_succ] at low high
      let j:=i/2
      have lo:13*2^p≤j:=by dsimp [j];omega
      have hi:j < 14*2^p:=by dsimp [j];omega
      have old:¬(0<disp (5+p) j ∧ disp (5+p) (j+1)<0):=fun a=> no ⟨j,seed_edge_signs.mpr ⟨⟨lo,hi⟩,a⟩⟩
      have L:=seed_disp_ne lo hi.le
      have R:=seed_disp_ne (j:=j+1) (by omega : 13*2^p≤j+1) (by omega)
      refine ⟨p,j,lo,hi,?_⟩
      rcases Nat.mod_two_eq_zero_or_one i with e|o
      · have ev:i=2*j:=by dsimp [j];omega
        rw [ev,even_disp] at pos
        rw [ev] at neg
        exact Or.inl ⟨pos,(le_of_not_gt (fun a=>old ⟨pos,a⟩)).lt_of_ne (Ne.symm R),neg⟩
      · have ev:i=2*j+1:=by dsimp [j];omega
        rw [show i+1=2*(j+1) by omega,even_disp] at neg
        rw [ev] at pos
        exact Or.inr ⟨(le_of_not_gt (fun a=>old ⟨a,neg⟩)).lt_of_ne L,neg,pos⟩
  · rintro ⟨k,j,lo,hi,hit⟩
    have l:=Nat.mul_le_mul_left 2 lo
    have r:=Nat.mul_lt_mul_of_pos_left hi (by decide : 0<2)
    rcases hit with ⟨a,_,m⟩|⟨_,b,m⟩
    · apply integer_row_adjacent.mpr ⟨5+(k+1),2*j,seed_edge_signs.mpr ?_⟩
      rw [pow_succ,←Nat.add_assoc 5 k 1]
      exact ⟨⟨by omega,by omega⟩,by simpa only [even_disp] using a,m⟩
    · apply integer_row_adjacent.mpr ⟨5+(k+1),2*j+1,seed_edge_signs.mpr ?_⟩
      rw [pow_succ,←Nat.add_assoc 5 k 1]
      exact ⟨⟨by omega,by omega⟩,m,by rw [show 2*j+1+1=2*(j+1) by omega,even_disp];exact b⟩

theorem curvature {n j:ℕ} (sz:j<2^n):
    let b:ℝ:=den n j;let d:ℝ:=den n (j+1)
    2*disp (n+1) (2*j+1)-disp n j-disp n (j+1)=(b-d)/(b*d*(b+d)) := by
  let a:ℝ:=(vertex n j).1;let b:ℝ:=(vertex n j).2
  let c:ℝ:=(vertex n (j+1)).1;let d:ℝ:=(vertex n (j+1)).2
  have bp:0<b:=by dsimp[b];exact_mod_cast positive n j
  have dp:0<d:=by dsimp[d];exact_mod_cast positive n (j+1)
  have det:b*c=a*d+1:=by dsimp[a,b,c,d];exact_mod_cast oriented n j sz
  have identity:(a/b+c/d)-2*((a+c)/(b+d))=(b-d)/(b*d*(b+d)):=by
    field_simp [bp.ne',dp.ne',(add_pos bp dp).ne']
    linarith only [congrArg (fun v:ℝ=>(b-d)*v) det]
  have bits: 2*((2*(j:ℝ)+1)/2^(n+1))-(j:ℝ)/2^n-((j:ℝ)+1)/2^n=0:=by rw [pow_succ];field_simp;ring
  unfold disp point
  rw [odd_vertex];simp only [add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  change 2*((2*(j:ℝ)+1)/2^(n+1)-(a+c)/(b+d))-((j:ℝ)/2^n-a/b)-(((j:ℝ)+1)/2^n-c/d)=(b-d)/(b*d*(b+d))
  linarith only [identity,bits]

#print axioms reversed_iff_flip
#print axioms curvature
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

