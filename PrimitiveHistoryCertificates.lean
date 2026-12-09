import HistoricalReversalPacket
open private MinkowskiSeparation.MixedGrowth.Chords.BirthFan.map_bounds from OrientedSuffixCylinders
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh

def exactRows (x y:ℚ):List Inequality:=[⟨1,0,x⟩,⟨-1,0,-x⟩,⟨0,1,y⟩,⟨0,-1,-y⟩]
def primitiveCheck (r e k:ℕ) (w:HistoryStep):Bool:=
  let range:=rationalBand 40 r ((r-e)/2)
  let Z:ℚ:=(r:ℚ)*e/2^k
  let M:ℚ:=(r:ℚ)^2/2^k
  w.check (49/400) range.1 range.2 24 1 ⟨1,-1,-1⟩ ⟨0,1,1⟩
    (exactRows Z M ++ fanTable (49/400) 4 false false range.1 range.2)

theorem rejected_history {b h t r k e:ℕ} {s:Bool} (fl:floorBound (49/400))
    (D:HistoryPacket b h s) (S:PrimitiveScale b h s t r k e) (odd:Odd r)
    (w:HistoryStep) (ok:primitiveCheck r e k w=true):False:=by
  let v:=θ b h s
  let rng:=rationalBand 40 r ((r-e)/2)
  let Z:ℚ:=(r:ℚ)*e/2^k
  let M:ℚ:=(r:ℚ)^2/2^k
  have late:=reversal_frontier_20000000 D.packet.edge
  have dep:=S.depth
  have room:41≤t+k:=by omega
  have ⟨l,u⟩:=phase_locked S odd 40 room
  change (rng.1:ℝ) ≤ v at l
  change v ≤ (rng.2:ℝ) at u
  have zq:z b h s=(Z:ℝ):=by simpa [Z] using S.disp_eq
  have mq:mass b h=(M:ℝ):=by simpa [M] using S.mass_eq
  have safe:∀v∈exactRows Z M,v.holds (z b h s) (mass b h):=by
    intro v hv
    simp only [exactRows,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> simp [Inequality.holds,zq,mq]
  have endpts:0≤(rng.1:ℝ) ∧ (rng.2:ℝ)≤1:=by
    have all:∀ (n r c:ℕ),0≤(rationalBand n r c).1 ∧ (rationalBand n r c).1≤(rationalBand n r c).2 ∧ (rationalBand n r c).2≤1:=by
      intro n
      induction n with
      | zero=>simp [rationalBand]
      | succ n ih=>
        intro d c
        obtain ⟨l,m,u⟩:=ih d (nextPhase d c)
        have lp:(0:ℝ)≤((rationalBand n d (nextPhase d c)).1:ℚ):=by exact_mod_cast l
        have mid:((rationalBand n d (nextPhase d c)).1:ℝ)≤(rationalBand n d (nextPhase d c)).2:=by exact_mod_cast m
        have up:((rationalBand n d (nextPhase d c)).2:ℝ)≤1:=by exact_mod_cast u
        have F:=MinkowskiSeparation.MixedGrowth.Chords.BirthFan.map_bounds (c%2==1) lp le_rfl mid up
        simp only [rationalBand]
        refine ⟨?_,?_,?_⟩
        · exact Rat.cast_nonneg.mp (by rw [cast_suffixMap];exact F.1)
        · exact (Rat.cast_le (K:=ℝ)).mp (by rw [cast_suffixMap,cast_suffixMap];exact F.2.2.1)
        · exact (Rat.cast_le (K:=ℝ)).mp (by rw [cast_suffixMap,Rat.cast_one];exact F.2.2.2)
    have G:=all 40 r ((r-e)/2)
    exact ⟨by exact_mod_cast G.1,by exact_mod_cast G.2.2⟩
  have H:=D.history fl 24 (by unfold level at late;omega)
  have R:=D.rows rng.1 rng.2 endpts.1 l u endpts.2
  have zp:0≤z b h s:=(show (0:ℝ)≤49/400 by norm_num).trans D.packet.box.dispLow
  have mp:0 ≤ mass b h:=(show (0:ℝ)≤121/100 by norm_num).trans D.packet.box.massLow.le
  apply history_sound l u zp mp w 24 1 _ _ _ (by simpa only [Rat.cast_div,Rat.cast_ofNat] using H) _ ok
  intro elt mem
  rcases List.mem_append.mp mem with a|a
  · exact safe elt a
  · exact R elt a

#print axioms rejected_history
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
