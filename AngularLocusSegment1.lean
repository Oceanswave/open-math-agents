import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((262/307),(.exclude (rewindRoute 15 21536 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((99/116),(.exclude (rewindRoute 15 5152 (.probe [false] (.lin 0 2 4) .emptyL)))),
  ((332/389),(.exclude (rewindRoute 16 58400 (.cut false (.lin 0 2 4) .emptyL)))),
  ((233/273),(.exclude (rewindRoute 16 25632 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((367/430),(.exclude (rewindRoute 16 42016 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((501/587),(.exclude (rewindRoute 17 74784 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((635/744),(.exclude (rewindRoute 18 140320 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((134/157),(.exclude (rewindRoute 17 9248 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((571/669),(.exclude (rewindRoute 18 246816 (.cut false (.lin 0 2 4) .emptyL)))),
  ((437/512),(.exclude (rewindRoute 18 115744 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((303/355),(.exclude (rewindRoute 17 50208 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((472/553),(.exclude (rewindRoute 17 82976 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((641/751),(.exclude (rewindRoute 18 148512 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((810/949),(.exclude (rewindRoute 18 17440 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((979/1147),(.exclude (rewindRoute 18 17440 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((1148/1345),(.exclude (rewindRoute 18 17440 (.probe [false,false] (.lin 0 2 4) .emptyL))))]
private theorem run:chainCheck locusLower locusUpper tiles (163/191) (1148/1345)=true:=by decide +kernel
theorem locusSegment1 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((163/191):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((1148/1345):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (163/191) (1148/1345) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
