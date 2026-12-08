import IntegerNormalRays
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh Set Bisection CenterGrowth

private theorem real_overlap {a b c d:ℝ} (ab:a ≤ b) (cd:c ≤ d):
    a ≤ d ∧ c ≤ b ↔ ∃ z,z∈Icc a b ∧ z∈Icc c d:=by
  constructor
  · rintro ⟨p,q⟩
    exact ⟨max a c,⟨le_max_left ..,max_le ab q⟩,⟨le_max_right ..,max_le p cd⟩⟩
  · rintro ⟨z,⟨l,r⟩,⟨u,v⟩⟩;exact ⟨l.trans v,u.trans r⟩

private theorem graph_overlap {n i:ℕ} (sz:i < 2^n):
    (let s:=mesh n i;s.a*2^n ≤ (i+1)*s.b ∧ i*s.d ≤ s.c*2^n) ↔
    ∃ z,z∈Bisection.cell n i ∧ insideFarey (mesh n i) z:=by
  let s:=mesh n i
  have b:0 < (s.b:ℝ):=by exact_mod_cast positive n i
  have d:0 < (s.d:ℝ):=by exact_mod_cast positive n (i+1)
  have m:0 < (2:ℝ)^n:=by positivity
  have up:(s.a:ℝ)/s.b ≤ (s.c:ℝ)/s.d:=by
    apply (div_le_div_iff₀ b d).mpr
    have id:=oriented n i sz
    exact_mod_cast (show s.a*s.d ≤ s.c*s.b by change s.b*s.c=s.a*s.d+1 at id;rw [Nat.mul_comm s.c];omega)
  have dy:(i:ℝ)/2^n ≤ ((i:ℝ)+1)/2^n:=by gcongr;linarith
  have a:((s.a:ℝ)/s.b ≤ ((i:ℝ)+1)/2^n) ↔ s.a*2^n ≤ (i+1)*s.b:=by rw [div_le_div_iff₀ b m];norm_cast
  have c:((i:ℝ)/2^n ≤ (s.c:ℝ)/s.d) ↔ i*s.d ≤ s.c*2^n:=by rw [div_le_div_iff₀ m d];norm_cast
  change (s.a*2^n ≤ (i+1)*s.b ∧ i*s.d ≤ s.c*2^n) ↔ _
  rw [←a,←c,real_overlap up dy]
  constructor
  · rintro ⟨z,⟨l,r⟩,dyad⟩;exact ⟨z,dyad,(div_le_iff₀ b).mp l,(le_div_iff₀ d).mp r⟩
  · rintro ⟨z,dyad,l,r⟩;exact ⟨z,⟨(div_le_iff₀ b).mpr l,(le_div_iff₀ d).mpr r⟩,dyad⟩

theorem normal_parent {n i:ℕ} (clean:normalCell (n+1) i):normalCell n (i/2):=by
  let j:=i/2
  obtain ⟨sz,lo,hi,l,r,ok⟩:=clean
  have jl:2*j ≤ i:=by dsimp [j];omega
  have jr:i ≤ 2*j+1:=by dsimp [j];omega
  have size:j < 2^n:=by rw [pow_succ] at sz;omega
  obtain ⟨z,hit,box⟩:=(graph_overlap sz).mp ⟨l,r⟩
  have old:insideFarey (mesh n j) z:=by
    by_cases even:i%2=0
    · have eq:i=2*j:=by dsimp [j];omega
      rw [eq,mesh_left] at box
      simp only [insideFarey,Box.left,Nat.cast_add] at box ⊢
      constructor  <;> nlinarith only [box.1,box.2]
    · have eq:i=2*j+1:=by dsimp [j];omega
      rw [eq,mesh_right] at box
      simp only [insideFarey,Box.right,Nat.cast_add] at box ⊢
      constructor  <;> nlinarith only [box.1,box.2]
  have oldHit:z∈Bisection.cell n j:=by
    obtain ⟨p,q⟩:=mem_cell.mp hit
    rw [pow_succ] at p q
    have lR:2*(j:ℝ) ≤ i:=by exact_mod_cast jl
    have rR:(i:ℝ) ≤ 2*j+1:=by exact_mod_cast jr
    apply mem_cell.mpr;constructor  <;> nlinarith only [p,q,lR,rR]
  obtain ⟨l',r'⟩:=(graph_overlap size).mpr ⟨z,oldHit,old⟩
  simp only [pow_succ] at lo hi
  refine ⟨size,by change _ ≤ 12*(j+1);omega,by change 7*j ≤ _;omega,l',r',?_⟩
  intro a le
  have pos:=ok ⟨a.val,by omega⟩ (by dsimp only;omega)
  have div (k:ℕ) (bound:k ≤ n):j/2^(n-k)=i/2^((n+1)-k):=by
    dsimp only [j];rw [Nat.div_div_eq_div_mul,show n+1-k=(n-k)+1 by omega,pow_succ,Nat.mul_comm 2]
  unfold interiorWord at pos ⊢
  dsimp only at pos ⊢
  change 2^(2*a.val+4)*(j/2^(n-a.val))  <  j/2^(n-(3*a.val+4)) ∧ _ at ⊢
  rw [div a.val (by omega),div (3*a.val+4) le]
  exact pos

theorem normal_ancestor {n i:ℕ} (clean:normalCell n i) {h:ℕ} (le:h ≤ n):normalCell h (i/2^(n-h)):=by
  induction n generalizing i with
  | zero=>have eq:h=0:=by omega
          subst h;simpa using clean
  | succ n ih=>
    rcases Nat.eq_or_lt_of_le le with eq|lt
    · subst h;simpa using clean
    · have smaller:=ih (normal_parent clean) (by omega)
      rw [Nat.div_div_eq_div_mul] at smaller
      rw [show n+1-h=(n-h)+1 by omega,pow_succ,Nat.mul_comm (2^(n-h)) 2]
      exact smaller

#print axioms normal_parent
#print axioms normal_ancestor
end MinkowskiSeparation.MixedGrowth

