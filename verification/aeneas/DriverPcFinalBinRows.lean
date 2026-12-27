import DriverPcFinalBinFlow
import Control_bald_layout_bin

/-! The last call at the metadata cut, then every write from bb1030
through construction of Ok and the normal drops ending at bb1655.
In particular the tuple moves at bb1165-67 and declaration order of
the 22 constructor operands are not source-order approximations. -/
namespace DriverPcFinalBin
open Aeneas.Control Aeneas.Control.Data

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Control_bald_layout_bin

def tailRows : Path :=
  [
    (1029,[⟨"_1394", .other "&two-phase-mut (*_1395) with_metadata(read _1395.metadata)"⟩,
      ⟨"_1386", .call "bald_layout_bin_names::mark_metadata_storage" (moves [1387,1388,1390,1394])⟩]),
    (1030,[⟨"_1399", .other "&_1377.build_id"⟩,
      ⟨"_1398", .call "core::option::{core::option::Option<T>}::is_some" (moves [1399])⟩]),
    (1031,[]),
    (1043,[]),
    (1044,[⟨"_1425", .other "&_18"⟩,
      ⟨"_1424", .call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref"
        (moves [1425])⟩]),
    (1045,[⟨"_1423", .other "&(*_1424) with_metadata(read _1424.metadata)"⟩,
      ⟨"_1422", .call "core::slice::{[T]}::iter" (moves [1423])⟩]),
    (1046,[⟨"_1421", .other "&two-phase-mut _1422"⟩,
      ⟨"_1426", .construct "bald_layout_bin::bin_finish::{closure#40}<'10002, '10003, '10004, '10005>" none
        []⟩,
      ⟨"_1420", .call "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::any"
        (moves [1421,1426])⟩]),
    (1047,[]),
    (1074,[]),
    (1075,[⟨"_1450", .use (.copy "_29" .bool)⟩]),
    (1076,[⟨"_1452", .other "&(*_8) with_metadata(read _8.metadata)"⟩,
      ⟨"_1453", .other "&(*_13.section_ordering) with_metadata(read _13.section_ordering.metadata)"⟩,
      ⟨"_1457", .other "&mut _18"⟩,
      ⟨"_1456", .other "&mut (*_1457)"⟩,
      ⟨"_1455", .call "alloc::vec::{impl core::ops::deref::DerefMut<[T]> for alloc::vec::Vec<T>}::deref_mut"
        (moves [1456])⟩]),
    (1077,[⟨"_1454", .other "&two-phase-mut (*_1455) with_metadata(read _1455.metadata)"⟩,
      ⟨"_1451", .call "bald_layout_bin_section_order::apply" (moves [1452,1453,1454])⟩]),
    (1078,[]),
    (1082,[⟨"_1469", .use (.copy "_12.mode" .other)⟩,
      ⟨"_1468", .call "bald_layout_default_names::{bald_layout_default_names::LinkMode}::script_merge"
        (moves [1469])⟩]),
    (1083,[]),
    (1112,[⟨"_1470", .construct "core::option::Option<bald_layout_string_gc::Used>" (some 0) []⟩]),
    (1113,[⟨"_1495", .other "&(*_1)"⟩,
      ⟨"_1496", .other "&(*_4)"⟩,
      ⟨"_1497", .other "&(*_8) with_metadata(read _8.metadata)"⟩,
      ⟨"_1501", .other "&mut _15.secs"⟩,
      ⟨"_1500", .other "&mut (*_1501)"⟩,
      ⟨"_1499", .call "alloc::vec::{impl core::ops::deref::DerefMut<[T]> for alloc::vec::Vec<T>}::deref_mut"
        (moves [1500])⟩]),
    (1114,[⟨"_1498", .other "&two-phase-mut (*_1499) with_metadata(read _1499.metadata)"⟩,
      ⟨"_1503", .other "&mut _18"⟩,
      ⟨"_1502", .other "&two-phase-mut (*_1503)"⟩,
      ⟨"_1507", .other "&mut _16"⟩,
      ⟨"_1506", .other "&mut (*_1507)"⟩,
      ⟨"_1505", .call "alloc::vec::{impl core::ops::deref::DerefMut<[T]> for alloc::vec::Vec<T>}::deref_mut"
        (moves [1506])⟩]),
    (1115,[⟨"_1504", .other "&two-phase-mut (*_1505) with_metadata(read _1505.metadata)"⟩,
      ⟨"_1511", .other "&_516"⟩,
      ⟨"_1510", .call "bald_layout_placement::merge::{impl core::ops::deref::Deref<[bald_layout_merge_types::FragMap<'link>]> for bald_layout_placement::merge::MergeRows<'link>}::deref"
        (moves [1511])⟩]),
    (1116,[⟨"_1509", .other "&(*_1510) with_metadata(read _1510.metadata)"⟩,
      ⟨"_1508", .call "core::slice::{[T]}::len" (moves [1509])⟩]),
    (1117,[⟨"_1514", .use (.copy "_13.script" .other)⟩,
      ⟨"_1516", .other "&_29"⟩,
      ⟨"_1517", .other "&_12.mode"⟩,
      ⟨"_1518", .other "&_1468"⟩,
      ⟨"_1515", .construct "bald_layout_bin::bin_finish::{closure#41}<'10246, '10247, '10248, '10249, '10250, '10251, '10252>" none
        (moves [1516,1517,1518])⟩,
      ⟨"_1513", .call "core::option::{core::option::Option<T>}::filter" (moves [1514,1515])⟩]),
    (1118,[⟨"_1519", .use (.copy "_1468" .bool)⟩,
      ⟨"_1520", .use (.copy "_13.script_tails" .bool)⟩,
      ⟨"_1522", .other "&_1470"⟩,
      ⟨"_1521", .call "core::option::{core::option::Option<T>}::as_ref" (moves [1522])⟩]),
    (1119,[⟨"_1525", .other "&_518"⟩,
      ⟨"_1524", .call "bald_layout_merge_types::{bald_layout_merge_types::MergeWritePlan<'link>}::is_empty"
        (moves [1525])⟩]),
    (1120,[⟨"_1523", .not (.move "_1524" .bool)⟩,
      ⟨"_1526", .other "&(*_13.script_apart) with_metadata(read _13.script_apart.metadata)"⟩,
      ⟨"_1512", .construct "bald_layout_script_merge::Policy<'10435>" none [(.move "_1513" .other), (.move "_1519" .bool), (.move "_1520" .bool), (.move "_1523" .bool), (.move "_1521" .other), (.move "_1526" .other)]⟩,
      ⟨"_1494", .call "bald_layout_script_merge::plan" [(.move "_1495" .other), (.move "_1496" .other), (.move "_1497" .other), (.move "_1498" .other), (.move "_1502" .other), (.move "_1504" .other), (.move "_1508" .usize), (.move "_1512" .other)]⟩]),
    (1121,[⟨"_1493", .call "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch"
        (moves [1494])⟩]),
    (1122,[]),
    (1123,[⟨"_1529", .use (.move "(_1493 as variant core::ops::control_flow::ControlFlow::Continue)._0" .other)⟩,
      ⟨"_1492", mv 1529⟩]),
    (1124,[]),
    (1125,[⟨"_1532", .other "&_15"⟩,
      ⟨"_1531", .other "&(*_1532)"⟩,
      ⟨"_1536", .other "&_18"⟩,
      ⟨"_1535", .other "&(*_1536)"⟩,
      ⟨"_1534", .call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref"
        (moves [1535])⟩]),
    (1126,[⟨"_1533", .other "&(*_1534) with_metadata(read _1534.metadata)"⟩,
      ⟨"_1530", .call "bald_layout_bin_hosted::own_contents" (moves [1531,1533])⟩]),
    (1127,[⟨"_1539", .other "&_13.script"⟩,
      ⟨"_1538", .call "core::option::{core::option::Option<T>}::is_none" (moves [1539])⟩]),
    (1128,[]),
    (1129,[⟨"_1540", .use (.copy "_636" .other)⟩,
      ⟨"_1542", .other "&_15.secs"⟩,
      ⟨"_1541", .construct "bald_layout_bin::bin_finish::{closure#42}<'10544, '10545, '10546, '10547>" none
        (moves [1542])⟩,
      ⟨"_1537", .call "core::option::{core::option::Option<T>}::is_none_or" (moves [1540,1541])⟩]),
    (1130,[]),
    (1132,[⟨"_1549", .other "&_18"⟩,
      ⟨"_1548", .other "&(*_1549)"⟩,
      ⟨"_1547", .call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref"
        (moves [1548])⟩]),
    (1133,[⟨"_1546", .other "&(*_1547) with_metadata(read _1547.metadata)"⟩,
      ⟨"_1553", .other "&mut _15.secs"⟩,
      ⟨"_1552", .other "&mut (*_1553)"⟩,
      ⟨"_1551", .call "alloc::vec::{impl core::ops::deref::DerefMut<[T]> for alloc::vec::Vec<T>}::deref_mut"
        (moves [1552])⟩]),
    (1134,[⟨"_1550", .other "&two-phase-mut (*_1551) with_metadata(read _1551.metadata)"⟩,
      ⟨"_1557", .other "&mut _16"⟩,
      ⟨"_1556", .other "&mut (*_1557)"⟩,
      ⟨"_1555", .call "alloc::vec::{impl core::ops::deref::DerefMut<[T]> for alloc::vec::Vec<T>}::deref_mut"
        (moves [1556])⟩]),
    (1135,[⟨"_1554", .other "&two-phase-mut (*_1555) with_metadata(read _1555.metadata)"⟩,
      ⟨"_1561", .other "&mut _599"⟩,
      ⟨"_1560", .other "&mut (*_1561)"⟩,
      ⟨"_1559", .call "alloc::vec::{impl core::ops::deref::DerefMut<[T]> for alloc::vec::Vec<T>}::deref_mut"
        (moves [1560])⟩]),
    (1136,[⟨"_1558", .other "&two-phase-mut (*_1559) with_metadata(read _1559.metadata)"⟩,
      ⟨"_1562", .use (.copy "_1537" .bool)⟩,
      ⟨"_1545", .call "bald_layout_bin_script::replay_all" [(.move "_1546" .other), (.move "_1550" .other), (.move "_1554" .other), (.move "_1558" .other), (.move "_1562" .bool)]⟩]),
    (1137,[⟨"_1544", .call "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch"
        (moves [1545])⟩]),
    (1138,[]),
    (1139,[⟨"_1565", .use (.move "(_1544 as variant core::ops::control_flow::ControlFlow::Continue)._0" .other)⟩,
      ⟨"_1543", mv 1565⟩]),
    (1140,[]),
    (1141,[⟨"_1567", .other "&_1377.riscv_attributes"⟩,
      ⟨"_1566", .call "core::option::{core::option::Option<T>}::is_some" (moves [1567])⟩]),
    (1142,[]),
    (1163,[]),
    (1164,[⟨"_1588", .other "&mut _15"⟩,
      ⟨"_1587", .other "&two-phase-mut (*_1588)"⟩,
      ⟨"_1589", mv 1530⟩,
      ⟨"_1586", .call "bald_layout_bin_hosted::restore_own" (moves [1587,1589])⟩]),
    (1165,[⟨"_1593", mv 516⟩,
      ⟨"_1594", mv 518⟩,
      ⟨"_1592", .construct "()<bald_layout_placement::merge::MergeRows<'10680>, bald_layout_merge_types::MergeWritePlan<'10681>>" none
        (moves [1593,1594])⟩]),
    (1166,[]),
    (1167,[⟨"_1590", .use (.move "_1592.0" .other)⟩,
      ⟨"_1591", .use (.move "_1592.1" .other)⟩]),
    (1168,[⟨"_1598", .other "&(*_4)"⟩,
      ⟨"_1599", mv 1492⟩,
      ⟨"_1603", .other "&_1543.merged"⟩,
      ⟨"_1602", .other "&(*_1603)"⟩,
      ⟨"_1601", .call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref"
        (moves [1602])⟩]),
    (1169,[⟨"_1600", .other "&(*_1601) with_metadata(read _1601.metadata)"⟩,
      ⟨"_1607", .other "&_15.secs"⟩,
      ⟨"_1606", .other "&(*_1607)"⟩,
      ⟨"_1605", .call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref"
        (moves [1606])⟩]),
    (1170,[⟨"_1604", .other "&(*_1605) with_metadata(read _1605.metadata)"⟩,
      ⟨"_1609", .other "&mut _1590"⟩,
      ⟨"_1608", .other "&two-phase-mut (*_1609)"⟩,
      ⟨"_1611", .other "&mut _1591"⟩,
      ⟨"_1610", .other "&two-phase-mut (*_1611)"⟩,
      ⟨"_1597", .call "bald_layout_script_merge::finish" (moves [1598,1599,1600,1604,1608,1610])⟩]),
    (1171,[⟨"_1596", .call "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch"
        (moves [1597])⟩]),
    (1172,[]),
    (1173,[⟨"_1614", .use (.move "(_1596 as variant core::ops::control_flow::ControlFlow::Continue)._0" .other)⟩,
      ⟨"_1595", mv 1614⟩]),
    (1174,[]),
    (1175,[⟨"_1616", .other "&_1377.gnu_property"⟩,
      ⟨"_1615", .call "core::option::{core::option::Option<T>}::is_none" (moves [1616])⟩]),
    (1176,[]),
    (1177,[⟨"_1618", .other "&_20"⟩,
      ⟨"_1617", .call "alloc::vec::{alloc::vec::Vec<T>}::is_empty" (moves [1618])⟩]),
    (1178,[]),
    (1179,[]),
    (1185,[⟨"_1629", mv 15⟩,
      ⟨"_1630", mv 16⟩,
      ⟨"_1631", mv 17⟩,
      ⟨"_1632", mv 18⟩,
      ⟨"_1633", .call "bald_script_class_spill_types::{impl core::default::Default for bald_script_class_spill_types::ClassSpills}::default"
        []⟩]),
    (1186,[⟨"_1634", mv 1590⟩,
      ⟨"_1635", mv 1591⟩,
      ⟨"_1636", .use (.copy "_517" .bool)⟩,
      ⟨"_1637", mv 599⟩,
      ⟨"_1638", .use (.copy "_636" .other)⟩,
      ⟨"_1639", .use (.copy "_637" .other)⟩,
      ⟨"_1640", mv 425⟩,
      ⟨"_1641", mv 1595⟩,
      ⟨"_1643", .use (.move "_1543.dots" .other)⟩,
      ⟨"_1642", .call "core::convert::{impl core::convert::Into<U> for T}::into" (moves [1643])⟩]),
    (1187,[⟨"_1644", .use (.move "_1543.data" .other)⟩,
      ⟨"_1645", .use (.move "_1543.fills" .other)⟩,
      ⟨"_1646", mv 1377⟩,
      ⟨"_1647", .use (.copy "_24" .bool)⟩,
      ⟨"_1648", mv 25⟩,
      ⟨"_1649", .use (.copy "_26" .bool)⟩,
      ⟨"_1650", mv 947⟩,
      ⟨"_1651", mv 468⟩,
      ⟨"_1628", .construct "bald_layout_bin_types::Bin<'10843>" none [(.move "_1629" .other), (.move "_1630" .other), (.move "_1631" .other), (.move "_1634" .other), (.move "_1635" .other), (.move "_1636" .bool), (.move "_1637" .other), (.move "_1638" .other), (.move "_1639" .other), (.move "_1632" .other), (.move "_1633" .other), (.move "_1641" .other), (.move "_1642" .other), (.move "_1644" .other), (.move "_1645" .other), (.move "_1640" .other), (.move "_1646" .other), (.move "_1647" .bool), (.move "_1648" .other), (.move "_1649" .bool), (.move "_1650" .other), (.move "_1651" .other)]⟩])] ++
  blanks 1188 16 ++
  [
    (1204,[⟨"_1652", .use (.copy "_13.linker_version" .bool)⟩]),
    (1207,[⟨"_1655", mv 1628⟩,
      ⟨"_0", .construct "core::result::Result<bald_layout_bin_types::Bin<'10919>, anyhow::Error>" (some 0) (moves [1655])⟩])] ++
  blanks 1208 37 ++
  [
    (1655,[])]

def choices (script version : Bool) : Answers :=
  [bit "_1398" false, bit "_1420" false, bit "_1450" false,
   opt "_13.section_ordering_script" false, opt "_13.script" script,
   branch "_1493" true, bit "_1538" (!script), branch "_1544" true,
   bit "_1566" false, branch "_1596" true, bit "_1615" true,
   bit "_1617" true, bit "_1652" version]

theorem tailPath :
    accepts fn_bin_finish data_fn_bin_finish tailRows 1029 (choices false false) = true := by
  simp only [accepts,fn_bin_finish,book_append]
  decide +kernel

#print axioms tailPath
end DriverPcFinalBin
