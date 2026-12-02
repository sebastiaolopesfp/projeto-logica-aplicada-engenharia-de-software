package controllers;
import database.DatabaseInMemory;
import models.Client;

import java.util.Optional;
import java.util.Scanner;

public class Auth {

    /*@ spec_public @*/ private DatabaseInMemory database;
    /*@ spec_public @*/ Scanner scanner = new Scanner(System.in);



    /*@
    public invariant database != null;
    public invariant scanner != null;
     @*/


    /*@
    requires database != null;

    assignable \everything;

    ensures this.database ==database;
    ensures this.database != null;


     @*/

    public Auth(DatabaseInMemory database) {
        this.database = database;
    }
   /*@
   requires database != null;
   requires scanner != null;

   assignable \everything;

   ensures this.database ==\old(this.database);


   @*/

    public void login() {
        System.out.print("CPF: ");
        String cpf = scanner.next();
        System.out.print("Senha: ");
        String senha = scanner.next();

        Optional<Client> client = database.findUserByCpf(cpf);
        if (client == null) {
            System.out.println("Usuário não encontrado");
            return;
        }

        client.ifPresent(c -> {
            if (c.validatePassword(senha)) {
                database.setClientLogged(c);
                System.out.println("Usuário autenticado: " + c.getName());
            } else {
                System.out.println("Senha inválida");
            }
        });
    }
 /*@
 requires database != null;

 assignable database.*;

 ensures database.getClientLogged() == null;
 ensures this.database == \old(this.database);
  @*/
    public void logout() {
        database.setClientLogged(null);
        System.out.println("Usuário deslogado");
    }
}
