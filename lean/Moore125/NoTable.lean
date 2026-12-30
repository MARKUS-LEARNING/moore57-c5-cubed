import Moore125.Run0
import Moore125.Run1
import Moore125.Run2
import Moore125.Run3
import Moore125.Run4
import Moore125.Run5
import Moore125.Run6
import Moore125.Run7
/-! # There is no five-step table of size 10 with one-to-one rows and no `x·x = x` -/
namespace Moore57
open Search
theorem all_parts : ∀ r < parts, part r = true := by
  intro r hr
  have hr : r < 64 := hr
  interval_cases r
  · exact p0
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact p5
  · exact p6
  · exact p7
  · exact p8
  · exact p9
  · exact p10
  · exact p11
  · exact p12
  · exact p13
  · exact p14
  · exact p15
  · exact p16
  · exact p17
  · exact p18
  · exact p19
  · exact p20
  · exact p21
  · exact p22
  · exact p23
  · exact p24
  · exact p25
  · exact p26
  · exact p27
  · exact p28
  · exact p29
  · exact p30
  · exact p31
  · exact p32
  · exact p33
  · exact p34
  · exact p35
  · exact p36
  · exact p37
  · exact p38
  · exact p39
  · exact p40
  · exact p41
  · exact p42
  · exact p43
  · exact p44
  · exact p45
  · exact p46
  · exact p47
  · exact p48
  · exact p49
  · exact p50
  · exact p51
  · exact p52
  · exact p53
  · exact p54
  · exact p55
  · exact p56
  · exact p57
  · exact p58
  · exact p59
  · exact p60
  · exact p61
  · exact p62
  · exact p63

theorem noTable0 : NoTable0 := noTable0_of_parts all_parts
end Moore57
