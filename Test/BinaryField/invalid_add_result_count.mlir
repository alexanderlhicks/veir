// RUN: not veir-opt %s 2>&1 | filecheck %s

// CHECK: Error verifying input program: binary_field.add: Expected 1 result(s)
"builtin.module"() ({
  %a = "test.test"() : () -> !binary_field.elem<8, 0x1b>
  "binary_field.add"(%a, %a) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> ()
}) : () -> ()
