import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((134705681/157817522),(.exclude (rewindRoute 53 5139187176080416 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((36029145/42210769),(.exclude (rewindRoute 53 635587548709920 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((153527479/179868630),(.exclude (rewindRoute 54 16961136197927968 (.cut false (.lin 0 2 4) .emptyL)))),
  ((117498334/137657861),(.exclude (rewindRoute 54 7953936943186976 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((81469189/95447092),(.exclude (rewindRoute 53 3450337315816480 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((126909233/148683415),(.exclude (rewindRoute 53 5702137129501728 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((172349277/201919738),(.exclude (rewindRoute 54 10205736756872224 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((217789321/255156061),(.exclude (rewindRoute 54 1198537502131232 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((263229365/308392384),(.exclude (rewindRoute 54 1198537502131232 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((308669409/361628707),(.exclude (rewindRoute 54 1198537502131232 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((354109453/414865030),(.exclude (rewindRoute 54 1198537502131232 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((399549497/468101353),(.exclude (rewindRoute 59 289428913653842976 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((45440044/53236323),(.exclude (rewindRoute 59 1198537502131232 (.cut true (.lin 2 0 3) (.lin 1 0 4))))),
  ((191171075/223970846),(.exclude (rewindRoute 55 33849634800567328 (.cut false (.lin 0 2 4) .emptyL)))),
  ((145731031/170734523),(.exclude (rewindRoute 55 15835236291085344 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((100290987/117498200),(.exclude (rewindRoute 54 6828037036344352 (.probe [] (.lin 0 2 4) .emptyL))))]
private theorem run:chainCheck locusLower locusUpper tiles (98676536/115606753) (100290987/117498200)=true:=by decide +kernel
theorem locusSegment13 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((98676536/115606753):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((100290987/117498200):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (98676536/115606753) (100290987/117498200) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
