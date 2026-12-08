import EighthFanObstruction
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan

theorem no_normalized_fan (θ z H:ℝ) (u:ℕ)
    (θp:0<θ) (θs:θ<1) (anchor:1/8≤z) (hp:0<H)
    (new_:ceilingAt (θ+u) z H) (old:∀ j≤u,floorAt (θ+u) z H j)
    (opposite:1/8≤|(1-θ)+(1-θ)^2*(z-2^u*H)|):False:=by
  obtain ⟨count,l,r⟩:=ancestor_window θp θs rfl anchor new_ old
  subst u
  let e:=1-θ
  have ep:0<e:=sub_pos.mpr θs
  have es:e<1/7:=by dsimp[e];norm_num at l;linarith only [l]
  have eq:θ+(3:ℕ)=4-e:=by dsimp[e];push_cast;ring
  have prior:=old 3 le_rfl
  rw [eq] at new_ prior
  have cut:=opposite_small ep es hp (by linarith only [anchor] : 0<z) new_ prior
  exact not_lt_of_ge (by simpa only [show (2:ℝ)^3=8 by norm_num] using opposite) cut
#print axioms no_normalized_fan
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

