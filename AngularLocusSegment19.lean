import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((49030796461/57443151185),.retain),
  ((61754324979/72349692074),.retain),
  ((136232178476/159605925037),.retain),
  ((210710031973/246862158000),.retain),
  ((285187885470/334118390963),.retain),
  ((359665738967/421374623926),.retain),
  ((434143592464/508630856889),.retain),
  ((1811052223353/2121779660519),.retain),
  ((1376908630889/1613148803630),(.exclude (rewindRoute 82 2120492504986101037958176 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((2319673669314/2717666750371),(.exclude (rewindRoute 82 3329418324600730212664352 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((942765038425/1104517946741),(.exclude (rewindRoute 81 911566685371471863252000 (.probe [false,true] (.lin 2 0 3) (.lin 1 0 4))))),
  ((1451386484386/1700405036593),(.exclude (rewindRoute 81 1516029595178786450605088 (.probe [true,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((508621445961/595887089852),(.exclude (rewindRoute 81 307103775564157275898912 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((583099299458/683143322815),(.exclude (rewindRoute 80 609335230467814569575456 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((657577152955/770399555778),(.exclude (rewindRoute 81 1213798140275129156928544 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((74477853497/87256232963),(.exclude (rewindRoute 81 4872320660499982222368 (.cut true (.lin 2 0 3) (.lin 1 0 4)))))]
private theorem run:chainCheck locusLower locusUpper tiles (36307267943/42536610296) (74477853497/87256232963)=true:=by decide +kernel
theorem locusSegment19 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((36307267943/42536610296):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((74477853497/87256232963):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (36307267943/42536610296) (74477853497/87256232963) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
