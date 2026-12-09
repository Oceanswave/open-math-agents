import AngularLocusSegment0
import AngularLocusSegment1
import AngularLocusSegment2
import AngularLocusSegment3
import AngularLocusSegment4
import AngularLocusSegment5
import AngularLocusSegment6
import AngularLocusSegment7
import AngularLocusSegment8
import AngularLocusSegment9
import AngularLocusSegment10
import AngularLocusSegment11
import AngularLocusSegment12
import AngularLocusSegment13
import AngularLocusSegment14
import AngularLocusSegment15
import AngularLocusSegment16
import AngularLocusSegment17
import AngularLocusSegment18
import AngularLocusSegment19
import AngularLocusSegment20
import AngularLocusSegment21
import AngularLocusSegment22
import AngularLocusSegment23
import AngularLocusSegment24
import AngularLocusSegment25
import AngularLocusSegment26
import AngularLocusSegment27
import AngularLocusSegment28
import AngularLocusSegment29
import AngularLocusSegment30
import AngularLocusSegment31
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem confined_history_angle {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  have L:=D.packet.box.angleLow
  have R:=D.packet.box.angleHigh
  by_cases cut:θ b h s ≤ ((163/191):ℝ)
  · exact locusSegment0 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((1148/1345):ℝ)
  · exact locusSegment1 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((3328/3899):ℝ)
  · exact locusSegment2 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((11278/13213):ℝ)
  · exact locusSegment3 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((18412/21571):ℝ)
  · exact locusSegment4 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((33461/39202):ℝ)
  · exact locusSegment5 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((665857/780100):ℝ)
  · exact locusSegment6 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((5057979/5925791):ℝ)
  · exact locusSegment7 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((1849867/2167254):ℝ)
  · exact locusSegment8 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((44134861/51707206):ℝ)
  · exact locusSegment9 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((7244834/8487851):ℝ)
  · exact locusSegment10 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((29571341/34644981):ℝ)
  · exact locusSegment11 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((98676536/115606753):ℝ)
  · exact locusSegment12 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((100290987/117498200):ℝ)
  · exact locusSegment13 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((2328743401/2728292602):ℝ)
  · exact locusSegment14 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((8942042353/10476254270):ℝ)
  · exact locusSegment15 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((37850890795/44345076959):ℝ)
  · exact locusSegment16 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((497386689352/582724753749):ℝ)
  · exact locusSegment17 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((36307267943/42536610296):ℝ)
  · exact locusSegment18 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((74477853497/87256232963):ℝ)
  · exact locusSegment19 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((9636282814/11289607563):ℝ)
  · exact locusSegment20 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((31466406514/36865188353):ℝ)
  · exact locusSegment21 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((2402416142/2814605587):ℝ)
  · exact locusSegment22 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((54850943/64261877):ℝ)
  · exact locusSegment23 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((247636469/290124170):ℝ)
  · exact locusSegment24 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((8348062/9780363):ℝ)
  · exact locusSegment25 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((208885/244724):ℝ)
  · exact locusSegment26 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((412029/482722):ℝ)
  · exact locusSegment27 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((15049/17631):ℝ)
  · exact locusSegment28 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((1189/1393):ℝ)
  · exact locusSegment29 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  by_cases cut:θ b h s ≤ ((5368/6289):ℝ)
  · exact locusSegment30 fl D L cut
  have L:=le_of_not_ge cut
  clear cut
  exact locusSegment31 fl D L R
#print axioms confined_history_angle
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
