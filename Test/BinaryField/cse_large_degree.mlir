// RUN: veir-opt %s -p=cse | filecheck %s

// Common-subexpression elimination (CSE) hashes result types. The hash of a binary-field type
// reads its degree and the value of its modulus tail, so the two identical casts to a type of
// degree 10^11 merge into one.
"builtin.module"() ({
  %0 = "test.test"() : () -> i8
  %1 = "builtin.unrealized_conversion_cast"(%0) : (i8) -> !binary_field.elem<100000000000, 0x3>
  %2 = "builtin.unrealized_conversion_cast"(%0) : (i8) -> !binary_field.elem<100000000000, 0x3>
  "test.test"(%1, %2) : (!binary_field.elem<100000000000, 0x3>, !binary_field.elem<100000000000, 0x3>) -> ()
}) : () -> ()

// CHECK:      %[[X:.*]] = "test.test"() : () -> i8
// CHECK-NEXT: %[[C:.*]] = "builtin.unrealized_conversion_cast"(%[[X]]) : (i8) -> !binary_field.elem<100000000000, 0x3>
// CHECK-NEXT: "test.test"(%[[C]], %[[C]]) : (!binary_field.elem<100000000000, 0x3>, !binary_field.elem<100000000000, 0x3>) -> ()
