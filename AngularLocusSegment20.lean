import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((385112796003/451187705704),(.exclude (rewindRoute 78 292936676115548340257824 (.cut false (.lin 0 2 4) .emptyL)))),
  ((310634942506/363931472741),(.exclude (rewindRoute 78 141820948663719693419552 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((236157089009/276675239778),(.exclude (rewindRoute 77 66263084937805370000416 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((161679235512/189419006815),(.exclude (rewindRoute 76 28484153074848208290848 (.probe [false,true] (.lin 2 0 3) (.lin 1 0 4))))),
  ((248880617527/291581780667),(.exclude (rewindRoute 76 47373619006326789145632 (.probe [true,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((87201382015/102162773852),(.exclude (rewindRoute 76 9594687143369627436064 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((99924910533/117069314741),(.exclude (rewindRoute 75 19039420109108917863456 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((112648439051/131975855630),(.exclude (rewindRoute 76 37928886040587498718240 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((12723528518/14906540889),(.exclude (rewindRoute 76 149954177630337008672 (.cut true (.lin 2 0 3) (.lin 1 0 4))))),
  ((52757431683/61809175927),(.exclude (rewindRoute 71 2068415561296130376736 (.probe [true,true] (.lin 2 0 3) (.lin 1 0 4))))),
  ((40033903165/46902635038),(.exclude (rewindRoute 72 2068415561296130376736 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((27310374647/31996094149),(.exclude (rewindRoute 71 887823940578719073312 (.probe [false,true] (.lin 2 0 3) (.lin 1 0 4))))),
  ((14586846129/17089553260),(.exclude (rewindRoute 70 297528130220013421600 (.probe [false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((16450163740/19272565631),(.exclude (rewindRoute 70 592676035399366247456 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((1863317611/2183012371),(.exclude (rewindRoute 70 2380225040660595744 (.cut true (.lin 2 0 3) (.lin 1 0 4))))),
  ((9636282814/11289607563),(.exclude (rewindRoute 67 143036648602695926816 (.cut false (.lin 0 2 4) .emptyL))))]
private theorem run:chainCheck locusLower locusUpper tiles (74477853497/87256232963) (9636282814/11289607563)=true:=by decide +kernel
theorem locusSegment20 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((74477853497/87256232963):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((9636282814/11289607563):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (74477853497/87256232963) (9636282814/11289607563) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
