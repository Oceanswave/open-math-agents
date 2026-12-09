import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((140774/164927),(.exclude (rewindRoute 34 16140764192 (.cut false (.lin 0 2 4) .emptyL)))),
  ((107313/125725),(.exclude (rewindRoute 34 7550829600 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((73852/86523),(.exclude (rewindRoute 33 3255862304 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((188095/220367),(.exclude (rewindRoute 34 13993280544 (.probe [true,true] (.lin 0 2 4) .emptyL)))),
  ((114243/133844),(.exclude (rewindRoute 34 5403345952 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((268877/315009),(.exclude (rewindRoute 35 26878182432 (.probe [true,true] (.lin 0 2 4) .emptyL)))),
  ((154634/181165),(.exclude (rewindRoute 34 9698313248 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((349659/409651),(.exclude (rewindRoute 34 1108378656 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((544684/638137),(.exclude (rewindRoute 37 87007724576 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((739709/866623),(.exclude (rewindRoute 38 155727201312 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((934734/1095109),(.exclude (rewindRoute 39 293166154784 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((195025/228486),(.exclude (rewindRoute 38 18288247840 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((820491/961265),(.exclude (rewindRoute 39 516504454176 (.cut false (.lin 0 2 4) .emptyL)))),
  ((625466/732779),(.exclude (rewindRoute 39 241626547232 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((430441/504293),(.exclude (rewindRoute 38 104187593760 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((665857/780100),(.exclude (rewindRoute 38 172907070496 (.probe [true] (.lin 0 2 4) .emptyL))))]
private theorem run:chainCheck locusLower locusUpper tiles (33461/39202) (665857/780100)=true:=by decide +kernel
theorem locusSegment6 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((33461/39202):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((665857/780100):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (33461/39202) (665857/780100) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
