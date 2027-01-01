// RUN: not veir-opt %s 2>&1 | filecheck %s

// CHECK: binary_field.constant: expected only 'value' property, but got 2 properties
"builtin.module"() ({
  %0 = "binary_field.constant"() <{"value" = 1 : i8, "unexpected" = true}> : () -> !binary_field.elem<8, 0x1b>
}) : () -> ()
