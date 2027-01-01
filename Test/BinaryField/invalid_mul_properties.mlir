// RUN: not veir-opt %s 2>&1 | filecheck %s

// CHECK: binary_field.mul: expected no properties, but got 1 property
"builtin.module"() ({
  %a = "test.test"() : () -> !binary_field.elem<8, 0x1b>
  %0 = "binary_field.mul"(%a, %a) <{unexpected = true}> : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
}) : () -> ()
