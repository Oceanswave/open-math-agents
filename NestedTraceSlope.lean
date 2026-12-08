import TraceStageSwitches
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket Set
noncomputable section

def low (v:TraceBracket):ℝ:=(v.b:ℝ)/v.n
def high (v:TraceBracket):ℝ:=(v.a:ℝ)/v.m
def middle (v:TraceBracket):ℝ:=(v.numerator:ℝ)/v.length

theorem middle_inside {v:TraceBracket} (r:Refinement v.a v.m v.b v.n):
    low v < middle v ∧ middle v < high v:=by
  have h:=r.invariants
  have mp:0 < (v.m:ℝ):=by exact_mod_cast (by have:=h.mp;omega : 0 < v.m)
  have np:0 < (v.n:ℝ):=by exact_mod_cast (by have:=h.np;omega : 0 < v.n)
  have len:0 < (v.m:ℝ)+(v.n:ℝ):=add_pos mp np
  have det:(v.a:ℝ)*v.n-(v.b:ℝ)*v.m=1:=by exact_mod_cast h.det
  unfold low high middle TraceBracket.length TraceBracket.numerator
  push_cast
  exact ⟨(div_lt_div_iff₀ np len).mpr (by nlinarith only [det]),(div_lt_div_iff₀ len mp).mpr (by nlinarith only [det])⟩

theorem nested_bounds:
    Monotone (fun i=>low (stage i)) ∧ Antitone (fun i=>high (stage i)):=by
  constructor
  · apply monotone_nat_of_le_succ
    intro i
    have p:=(middle_inside (stage_refines i)).1.le
    change low (stage i) ≤ low (stage i).next
    unfold next;split
    · exact p
    · exact le_rfl
  · apply antitone_nat_of_succ_le
    intro i
    have p:=(middle_inside (stage_refines i)).2.le
    change high (stage i).next ≤ high (stage i)
    unfold next;split
    · exact le_rfl
    · exact p

theorem all_endpoints_ordered (i j:ℕ):low (stage i) < high (stage j):=by
  have gap (k:ℕ):low (stage k) < high (stage k):=
    (middle_inside (stage_refines k)).1.trans (middle_inside (stage_refines k)).2
  rcases le_total i j with le_|le_
  · exact (nested_bounds.1 le_).trans_lt (gap j)
  · exact (gap i).trans_le (nested_bounds.2 le_)

def traceSlope:ℝ:=sSup (range (fun i=>low (stage i)))

theorem trace_slope_strict (i:ℕ):low (stage i) < traceSlope ∧ traceSlope < high (stage i):=by
  have upper (j:ℕ):∀t∈range (fun i=>low (stage i)),t ≤ high (stage j):=by
    rintro t ⟨k,rfl⟩;exact (all_endpoints_ordered k j).le
  have above (j:ℕ):low (stage j) ≤ traceSlope:=le_csSup ⟨high (stage 0),upper 0⟩ (mem_range_self j)
  have below (j:ℕ):traceSlope ≤ high (stage j):=csSup_le (range_nonempty _) (upper j)
  obtain ⟨⟨j,ij,yes⟩,⟨k,ik,no⟩⟩:=later_trace_choices i
  have l:low (stage j) < low (stage (j+1)):=by
    change low (stage j) < low (stage j).next
    rw [next,if_pos yes];exact (middle_inside (stage_refines j)).1
  have u:high (stage (k+1)) < high (stage k):=by
    change high (stage k).next < high (stage k)
    rw [next,if_neg (by rw [no];decide)];exact (middle_inside (stage_refines k)).2
  exact ⟨(nested_bounds.1 ij).trans_lt (l.trans_le (above _)),(below _).trans_lt (u.trans_le (nested_bounds.2 ik))⟩

theorem trace_slope_inside (i:ℕ):(stage i).inside traceSlope:=by
  have h:=(stage_refines i).invariants
  have m:0 < ((stage i).m:ℝ):=by exact_mod_cast (by have:=h.mp;omega : 0 < (stage i).m)
  have n:0 < ((stage i).n:ℝ):=by exact_mod_cast (by have:=h.np;omega : 0 < (stage i).n)
  obtain ⟨l,u⟩:=trace_slope_strict i
  exact ⟨by simpa only [mul_comm traceSlope] using (div_lt_iff₀ n).mp l,
    by simpa only [mul_comm traceSlope] using (lt_div_iff₀ m).mp u⟩

#print axioms nested_bounds
#print axioms trace_slope_inside
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

