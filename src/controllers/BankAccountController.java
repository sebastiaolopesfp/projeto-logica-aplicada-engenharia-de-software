package controllers;

import database.DatabaseInMemory;
import models.BankAccount;
import models.Client;

import java.util.Scanner;



public class BankAccountController {
   /*@ spec_public @*/ DatabaseInMemory database;
   /*@ spec_public @*/ Scanner scanner = new Scanner(System.in);

    //@ public normal_behavior
    //@ requires database != null;
    //@ ensures this.database == database;

    public BankAccountController(DatabaseInMemory database) {
        this.database = database;
    }



    //@ public normal_behavior
    //@ requires database != null;
    //@ requires scanner != null;
    //@ requires BankAccount.counter < Integer.MAX_VALUE;
    //@ assignable BankAccount.counter,
    //@           database.bankAccounts.*,
    //@           scanner.*,
    //@           System.out.outputText;
    //@ ensures \old(database.getClientLogged()) == null ==>
    //@         database.bankAccounts.size() ==
    //@         \old(database.bankAccounts.size());
    //@ ensures \old(database.getClientLogged()) != null ==>
    //@         database.bankAccounts.size() ==
    //@         \old(database.bankAccounts.size()) + 1;
    //@ ensures \old(database.getClientLogged()) == null ==>
    //@         BankAccount.counter == \old(BankAccount.counter);
    //@ ensures \old(database.getClientLogged()) != null ==>
    //@         BankAccount.counter == \old(BankAccount.counter) + 1;
    //@ ensures \old(database.getClientLogged()) != null ==>
    //@         database.bankAccounts.get(
    //@         database.bankAccounts.size() - 1) != null;

    public void addAccount() {
        System.out.print("Tipo da conta (corrente/poupanca): : ");
        String accountType = scanner.next();
        Client client = database.getClientLogged();

        if (client == null) {
            System.out.println("Usuário não autenticado");
            return;
        }

        BankAccount account = BankAccount.createAccount(accountType, client.getCpf());
        database.addAccount(account);
    }

    //@ public behavior
    //@ requires database != null;
    //@ requires scanner != null;
    //@ assignable scanner.*, System.out.outputText;
    //@ ensures database.bankAccounts.size() ==
    //@         \old(database.bankAccounts.size());

    public void checkBalance() {
        System.out.print("Número da conta: ");
        int accountNumber = scanner.nextInt();
        BankAccount account = database.findBankAccountByNumber(accountNumber).orElse(null);

        if (account == null) {
            System.out.println("Conta não encontrada");
        }

        System.out.println("Saldo: " + account.getBalance());
    }


    //@ public behavior
    //@ requires database != null;
    //@ requires scanner != null;
    //@ assignable \everything;
    //@ ensures database.bankAccounts.size() ==
    //@         \old(database.bankAccounts.size());

    public void deposit() {
        System.out.print("Número da conta: ");
        int accountNumber = scanner.nextInt();
        BankAccount account = database.findBankAccountByNumber(accountNumber).orElse(null);

        if (account == null) {
            System.out.println("Conta não encontrada");
            return;
        }

        System.out.print("Valor para depositar: ");
        double depositValue = scanner.nextDouble();
        account.deposit(depositValue);
    }


    //@ public behavior
    //@ requires database != null;
    //@ requires scanner != null;
    //@ assignable \everything;
    //@ ensures database.bankAccounts.size() ==
    //@         \old(database.bankAccounts.size());

    public void withdraw() {
        System.out.print("Número da conta: ");
        int accountNumber = scanner.nextInt();
        BankAccount account = database.findBankAccountByNumber(accountNumber).orElse(null);

        if (account == null) {
            System.out.println("Conta não encontrada");
            return;
        }

        System.out.print("Valor para sacar: ");
        double withdrawValue = scanner.nextDouble();

        if (account.getBalance() < withdrawValue) {
            System.out.println("Saldo insuficiente");
            return;
        }

        account.withdraw(withdrawValue);
    }

    //@ public behavior
    //@ requires database != null;
    //@ requires scanner != null;
    //@ assignable \everything;
    //@ ensures database.bankAccounts.size() ==
    //@         \old(database.bankAccounts.size());

    public void transfer() {
        System.out.print("Número da conta origem: ");
        int accountNumberOrigin = scanner.nextInt();
        BankAccount accountOrigin = database.findBankAccountByNumber(accountNumberOrigin).orElse(null);

        if (accountOrigin == null) {
            System.out.println("Conta origem não encontrada");
            return;
        }

        System.out.print("Número da conta destino: ");
        int accountNumberDestiny = scanner.nextInt();
        BankAccount accountDestiny = database.findBankAccountByNumber(accountNumberDestiny).orElse(null);

        if (accountDestiny == null) {
            System.out.println("Conta destino não encontrada");
            return;
        }

        System.out.print("Valor para transferir: ");
        double transferValue = scanner.nextDouble();

        if (accountOrigin.getBalance() < transferValue) {
            System.out.println("Saldo insuficiente");
            return;
        }

        accountOrigin.withdraw(transferValue);
        accountDestiny.deposit(transferValue);
    }

    //@ public normal_behavior
    //@ requires database != null;
    //@ assignable System.out.outputText;
    //@ ensures database.bankAccounts.size() ==
    //@         \old(database.bankAccounts.size());

    public void listAccounts() {
        if (database.getClientLogged() == null) {
            System.out.println("Usuário não autenticado");
            return;
        }
        database.listBankAccount().forEach(account -> {
            System.out.println("Número da conta: " + account.getAccountNumber());
            System.out.println("Saldo: " + account.getBalance());
            System.out.println("Tipo da conta: " + account.getAccountType());
            System.out.println("CPF do cliente: " + account.getCpfClient());
        });
    }
}
